import RankEquations
/- Kernel projection by a fixed scan. The operation uses 0⁻¹ = 0, so a zero
   pivot is harmless and every subsequent step on a solved row is idle. -/
namespace HardRank.Elim
open Matrix
variable {F : Type} [Field F] {m n : ℕ}

abbrev Vec (F : Type) (n : ℕ) := Fin n → F
abbrev Sq (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F

/-- For each coordinate, either its column has vanished or its row still
    reads that coordinate unchanged. -/
def Reduced (P : Sq F n) := ∀ i, P.col i = 0 ∨ ∀ j, P i j = if i = j then 1 else 0

structure Projects (P : Sq F n) (S : Vec F n → Prop) : Prop where
  clean : Reduced P
  into : ∀ v, S (P *ᵥ v)
  fixes : ∀ v, S v → P *ᵥ v = v

variable (P : Sq F n) (a : Vec F n)

def pivot (k : Fin n) : Sq F n :=
  P - vecMulVec (P.col k) (((a ᵥ* P) k)⁻¹ • (a ᵥ* P))

theorem pivot_apply (k i j : Fin n) :
    pivot P a k i j = P i j - P i k * (((a ᵥ* P) k)⁻¹ * ((a ᵥ* P) j)) := rfl

theorem pivot_vanish (k : Fin n) (h : (a ᵥ* P) k ≠ 0) :
    a ᵥ* pivot P a k = 0 := by
  rw [pivot,vecMul_sub,vecMul_vecMulVec,← vecMul_apply,smul_smul,mul_inv_cancel₀ h,
    one_smul,sub_self]

theorem pivot_skip (k : Fin n) (h : (a ᵥ* P) k = 0) :
    pivot P a k = P := by ext i j; simp [pivot_apply,h]

theorem pivot_clean (k : Fin n) (hp : Reduced P) : Reduced (pivot P a k) := by
  by_cases h : (a ᵥ* P) k = 0
  · rw [pivot_skip _ _ _ h]; exact hp
  intro i
  by_cases hi : i = k
  · subst i; left; funext j; simp [col_apply,pivot_apply,inv_mul_cancel₀ h]
  rcases hp i with e | e
  · have he : (a ᵥ* P) i = 0 := by rw [vecMul_apply,e,dotProduct_zero]
    left
    funext j
    have hj : P j i = 0 := congrFun e j
    simp [col_apply,pivot_apply,he,hj]
  · right; intro j; simp [pivot_apply,e,hi]

theorem pivot_range (k : Fin n) (v : Vec F n) : ∃ w, pivot P a k *ᵥ v = P *ᵥ w := by
  let z := (((a ᵥ* P) k)⁻¹ • (a ᵥ* P)) ⬝ᵥ v
  refine ⟨v - z • Pi.single k 1,?_⟩
  rw [pivot,sub_mulVec,vecMulVec_mulVec,mulVec_sub,mulVec_smul,mulVec_single_one]
  funext i
  change (P *ᵥ v) i - P i k * z = (P *ᵥ v) i - z * P i k
  rw [mul_comm z]

theorem pivot_fixes (k : Fin n) (v : Vec F n) (h : P *ᵥ v = v) (ha : a ⬝ᵥ v = 0) :
    pivot P a k *ᵥ v = v := by
  rw [pivot,sub_mulVec,vecMulVec_mulVec,smul_dotProduct,← dotProduct_mulVec,h,ha]
  simp

def scan : ℕ → Sq F n
  | 0 => P
  | i+1 =>
    let Q := scan i
    if h : i < n then pivot Q a ⟨i,h⟩ else Q

theorem scan_spec {S : Vec F n → Prop} (h : Projects P S) (i : ℕ) :
    Reduced (scan P a i) ∧
    (∀ v, S (scan P a i *ᵥ v)) ∧
    (∀ v, S v → a ⬝ᵥ v = 0 → scan P a i *ᵥ v = v) ∧
    ∀ k : Fin n, k.val < i → (a ᵥ* scan P a i) k = 0 := by
  induction i with
  | zero => exact ⟨h.clean,h.into,fun v hv _ => h.fixes v hv,fun k hk => by omega⟩
  | succ i ih =>
    obtain ⟨hc,hr,hf,hs⟩ := ih
    simp only [scan]
    split
    · rename_i hi
      let k : Fin n := ⟨i,hi⟩
      refine ⟨pivot_clean _ _ _ hc,?_,fun v hv ha => pivot_fixes _ _ _ v (hf v hv ha) ha,?_⟩
      · intro v
        obtain ⟨w,e⟩ := pivot_range (scan P a i) a k v
        rw [e]; exact hr w
      intro j hj
      by_cases hz : (a ᵥ* scan P a i) k = 0
      · rw [pivot_skip _ _ _ hz]
        by_cases he : j.val = i
        · exact (show k = j from Fin.ext he.symm) ▸ hz
        exact hs j (by omega)
      rw [pivot_vanish _ _ _ hz]
      rfl
    · exact ⟨hc,hr,hf,fun j _ => hs j (by omega)⟩

theorem scan_done {S : Vec F n → Prop} (h : Projects P S) :
    Projects (scan P a n) (fun v => S v ∧ a ⬝ᵥ v = 0) := by
  obtain ⟨hc,hr,hf,hs⟩ := scan_spec P a h n
  refine ⟨hc,fun v => ⟨hr v,?_⟩,fun v hv => hf v hv.1 hv.2⟩
  have e : a ᵥ* scan P a n = 0 := funext (fun j => hs j j.isLt)
  rw [dotProduct_mulVec,e,zero_dotProduct]

variable (H : Matrix (Fin m) (Fin n) F)

def reduce : ℕ → Sq F n
  | 0 => 1
  | i+1 =>
    let Q := reduce i
    if h : i < m then scan Q (H ⟨i,h⟩) n else Q

theorem reduce_spec (i : ℕ) :
    Projects (reduce H i) (fun v => ∀ j : Fin m, j.val < i → (H *ᵥ v) j = 0) := by
  induction i with
  | zero =>
    refine ⟨fun j => Or.inr (fun k => one_apply),fun _ _ hj => by omega,
      fun v _ => one_mulVec v⟩
  | succ i ih =>
    rw [reduce]
    split
    · rename_i hi
      have e : (fun v => ∀ j : Fin m, j.val < i+1 → (H *ᵥ v) j = 0) =
          (fun v => (∀ j : Fin m, j.val < i → (H *ᵥ v) j = 0) ∧ H ⟨i,hi⟩ ⬝ᵥ v = 0) := by
        funext v
        apply propext
        constructor
        · exact fun h => ⟨fun j hj => h j (by omega),h ⟨i,hi⟩ (by simp)⟩
        · rintro ⟨h,g⟩ j hj
          by_cases he : j.val = i
          · rw [show j = ⟨i,hi⟩ from Fin.ext he]; exact g
          exact h j (by omega)
      rw [e]; exact scan_done _ _ ih
    · exact ⟨ih.clean,fun v j _ => ih.into v j (by omega),
        fun v h => ih.fixes v (fun j hj => h j (by omega))⟩

theorem projects : Projects (reduce H m) (fun v => H *ᵥ v = 0) := by
  have h := reduce_spec H m
  exact ⟨h.clean,fun v => funext fun j => h.into v j j.isLt,
    fun v hv => h.fixes v (fun j _ => congrFun hv j)⟩

end HardRank.Elim
#print axioms HardRank.Elim.projects
