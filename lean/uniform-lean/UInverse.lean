import UCanSolve

namespace HardRank
noncomputable section
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {m n : ℕ}
    (e : M ≃ₗ[K] (Fin n → K)) (f : N ≃ₗ[K] (Fin m → K)) (L : M →ₗ[K] N)

def liftImage : N →ₗ[K] M :=
  e.symm.toLinearMap.comp ((Elim.solve (coeff e f L)).comp f.toLinearMap)

theorem liftImage_on (x : M) : L (liftImage e f L (L x)) = L x := by
  apply f.injective
  rw [← coeff_eval e f L]
  simp only [liftImage,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  conv => lhs; rw [← coeff_eval e f L x]
  rw [Elim.solve_eq,coeff_eval]

/-- A computable linear map with kernel equal to the image of L. -/
def cut : N →ₗ[K] N := LinearMap.id - L.comp (liftImage e f L)

theorem cut_eq (y : N) : cut e f L y = 0 ↔ y ∈ LinearMap.range L := by
  simp only [cut,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,sub_eq_zero]
  exact ⟨fun h => ⟨_,h.symm⟩,fun ⟨x,hx⟩ => by rw [← hx,liftImage_on]⟩

def toKer : M →ₗ[K] M := LinearMap.id - (liftImage e f L).comp L

theorem toKer_zero (x : M) : L (toKer e f L x) = 0 := by
  simp [toKer,liftImage_on]

theorem toKer_fix (x : M) (h : L x = 0) : toKer e f L x = x := by simp [toKer,h]

theorem image_ker {W : Type} [AddCommGroup W] [Module K W] (g : M →ₗ[K] W) (z : W) :
    z ∈ LinearMap.range (g.comp (toKer e f L)) ↔ ∃ x, L x = 0 ∧ g x = z := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨_,toKer_zero e f L x,h⟩
  · rintro ⟨x,h,hg⟩; exact ⟨x,by rw [LinearMap.comp_apply,toKer_fix _ _ _ _ h,hg]⟩

section Families
variable {X Y : Type} {A : View X} {B : View Y} {u : Y → X}
    {K M N T : X → Type} [∀ x, Field (K x)] [∀ x, AddCommGroup (M x)] [∀ x, Module (K x) (M x)]
    [∀ x, AddCommGroup (N x)] [∀ x, Module (K x) (N x)]
    [∀ x, AddCommGroup (T x)] [∀ x, Module (K x) (T x)]
    {r : (x : X) → Numbering (K x)} {n m t : X → ℕ}
    {e : (x : X) → M x ≃ₗ[K x] (Fin (n x) → K x)}
    {f : (x : X) → N x ≃ₗ[K x] (Fin (m x) → K x)}
    {g : (x : X) → T x ≃ₗ[K x] (Fin (t x) → K x)}
    {L L' : (x : X) → M x →ₗ[K x] N x} {J : (x : X) → N x →ₗ[K x] T x}

structure MapCan (A : View X) (r : (x : X) → Numbering (K x))
    (e : (x : X) → M x ≃ₗ[K x] (Fin (n x) → K x))
    (f : (x : X) → N x ≃ₗ[K x] (Fin (m x) → K x))
    (L : (x : X) → M x →ₗ[K x] N x) : Prop where
  src : NatCan A n
  dst : NatCan A m
  eval : ∀ {Y : Type} {B : View Y} {u : Y → X} {v : (y : Y) → M (u y)},
    Access A B u → Vector B (fun y => r (u y)) (fun y => e (u y) (v y)) →
    Vector B (fun y => r (u y)) (fun y => f (u y) (L (u y) (v y)))

namespace MapCan

theorem pull (h : MapCan A r e f L) (a : Access A B u) :
    MapCan B (fun y => r (u y)) (fun y => e (u y)) (fun y => f (u y)) (fun y => L (u y)) where
  src := h.src.pull a
  dst := h.dst.pull a
  eval b := h.eval (a.trans b)

theorem apply (h : MapCan A r e f L) {v : (x : X) → M x}
    (hv : Vector A r (fun x => e x (v x))) :
    Vector A r (fun x => f x (L x (v x))) := h.eval (v:=v) (Access.refl A) hv

theorem mat (h : MapCan A r e f L) (k : FieldOps A r) :
    Mat A r (fun x => coeff (e x) (f x) (L x)) :=
  k.coeff h.src h.dst (fun v a hv => h.eval (v:=v) a hv)

theorem of_mat (k : FieldOps A r) (hn : NatCan A n) (hm : NatCan A m)
    (hh : Mat A r (fun x => coeff (e x) (f x) (L x))) :
    MapCan A r e f L where
  src := hn
  dst := hm
  eval := by
    intro Y B u v a hv
    exact (k.pull a).applyCoeff (hn.pull a) (hm.pull a) (e:=fun y => e (u y))
      (f:=fun y => f (u y)) (L:=fun y => L (u y)) (v:=v) (hh.pull a) hv

theorem compose (hj : MapCan A r f g J) (h : MapCan A r e f L) :
    MapCan A r e g (fun x => (J x).comp (L x)) where
  src := h.src
  dst := hj.dst
  eval := by
    intro Y B u v a hv
    exact hj.eval (v:=fun y => L (u y) (v y)) a (h.eval (v:=v) a hv)

theorem identity (r : (x : X) → Numbering (K x))
    (e : (x : X) → M x ≃ₗ[K x] (Fin (n x) → K x)) (hn : NatCan A n) :
    MapCan A r e e (fun _ => LinearMap.id) where
  src := hn
  dst := hn
  eval _ h := h

theorem sub (h : MapCan A r e f L) (h' : MapCan A r e f L') (k : FieldOps A r) :
    MapCan A r e f (fun x => L x - L' x) where
  src := h.src
  dst := h.dst
  eval := by
    intro Y B u v a hv
    apply ((k.pull a).vsub (h.dst.pull a) (h.eval (v:=v) a hv) (h'.eval (v:=v) a hv)).cong
    intro y; rw [LinearMap.sub_apply,map_sub]

theorem lift (h : MapCan A r e f L) (k : FieldOps A r) :
    MapCan A r f e (fun x => liftImage (e x) (f x) (L x)) where
  src := h.dst
  dst := h.src
  eval := by
    intro Y B u v a hv
    apply ((k.pull a).solve (h.dst.pull a) (h.src.pull a) ((h.mat k).pull a) hv).cong
    intro y; simp [liftImage]

theorem out (h : MapCan A r e f L) (k : FieldOps A r) :
    MapCan A r f f (fun x => cut (e x) (f x) (L x)) :=
  (identity r f h.dst).sub (h.compose (h.lift k)) k

theorem ker (h : MapCan A r e f L) (k : FieldOps A r) :
    MapCan A r e e (fun x => toKer (e x) (f x) (L x)) :=
  (identity r e h.src).sub ((h.lift k).compose h) k

end MapCan
end Families
end
end HardRank
#print axioms HardRank.liftImage_on
#print axioms HardRank.MapCan.out
#print axioms HardRank.MapCan.ker
