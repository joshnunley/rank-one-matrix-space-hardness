import GridExchange
open AxisFit
open scoped Classical
noncomputable section
namespace Transport

def Adjacent (n : ℕ) (l r : List ℕ) : Prop :=
  l = r ∨ ∃ p i j s, i < n ∧ j < n ∧ i ≠ j ∧ l = p ++ i::j::s ∧ r = p ++ j::i::s

theorem bubble (n i : ℕ) (hi : i < n) (p s : List ℕ)
    (hs : ∀ j ∈ s, j < n ∧ i ≠ j) :
    ∃ r : ℕ → List ℕ, r 0 = p ++ i::s ∧ (∀ k ≥ s.length, r k = p ++ s ++ [i]) ∧
      ∀ k, Adjacent n (r k) (r (k+1)) := by
  induction s generalizing p with
  | nil => exact ⟨fun _ => p ++ [i],rfl,by simp,fun _ => Or.inl rfl⟩
  | cons j s ih =>
    obtain ⟨r,hr,he,ha⟩ := ih (p ++ [j]) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    refine ⟨fun k => match k with | 0 => p ++ i::j::s | k+1 => r k, rfl,?_,?_⟩
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k =>
        change r k = _
        rw [he k (by simpa using hk)]
        simp
    intro k
    cases k with
    | zero =>
      have h := hs j (by simp)
      exact Or.inr ⟨p,i,j,s,hi,h.1,h.2,rfl,by simpa using hr⟩
    | succ k => exact ha k

/-- The default list is fixed even if an invalid direction is requested. -/
structure Orders (n i : ℕ) where
  plan : ℕ → List ℕ
  rest : List ℕ
  start : plan 0 = List.range n
  last : i < n → plan n = rest ++ [i]
  omitDir : i ∉ rest
  swap : ∀ k, Adjacent n (plan k) (plan (k+1))
  perm : ∀ {T : Type} [Nonempty T] (z : Pair T n), travel (rest ++ [i]) z =
    travel (List.range n) z

theorem adj_travel {n : ℕ} {l r : List ℕ} (h : Adjacent n l r) {T : Type}
    [Nonempty T] (z : Pair T n) : travel l z = travel r z := by
  rcases h with rfl | ⟨p,i,j,s,_,_,hne,rfl,rfl⟩
  · rfl
  rw [travel_append,travel_append]
  simp only [travel,flip_comm hne]

theorem orders_exist (n i : ℕ) : Nonempty (Orders n i) := by
  by_cases hi : i < n
  · obtain ⟨p,s,h⟩ := List.append_of_mem (List.mem_range.mpr hi)
    have hn : (p ++ i::s).Nodup := h ▸ List.nodup_range
    obtain ⟨_,hd,hc⟩ := List.nodup_append.mp hn
    have ho := (List.nodup_cons.mp hd).1
    have hs (j : ℕ) (hj : j ∈ s) : j < n ∧ i ≠ j := by
      refine ⟨List.mem_range.mp (by rw [h]; simp [hj]),fun e => ho (e.symm ▸ hj)⟩
    obtain ⟨r,hr,he,ha⟩ := bubble n i hi p s hs
    have hl : s.length ≤ n := by
      have := congrArg List.length h
      simp at this
      omega
    refine ⟨⟨r,p ++ s,hr.trans h.symm,fun _ => he n hl,?_,ha,?_⟩⟩
    · intro hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hc i hx i (by simp) rfl
      · exact ho hx
    intro T _ z
    have hp (k : ℕ) : travel (r k) z = travel (List.range n) z := by
      induction k with
      | zero => rw [hr,h]
      | succ k ih => exact (adj_travel (ha k) z).symm.trans ih
    simpa only [he n hl] using hp n
  refine ⟨⟨fun _ => List.range n,List.range n,rfl,fun h => False.elim (hi h),
    fun h => hi (List.mem_range.mp h),fun _ => Or.inl rfl,?_⟩⟩
  intro T _ z
  rw [travel_append]
  have he (x : Cube T n) (a : T) : setCoord n i a x = x :=
    cube_ext fun j hj => coord_other (by omega) a x
  simp [travel,flip,he]

def orders (n i : ℕ) := Classical.choice (orders_exist n i)

end Transport

#print axioms Transport.orders_exist
