import UNameBits
namespace HardRank.Named
open Outer.Penalty
open scoped Classical
noncomputable section

theorem tab_length {n : ℕ} (f : Fin n → V) :
    (V.tab f).weight = 2+n+∑ i, (f i).weight := by
  induction n with
  | zero => simp [V.tab,V.list]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have he := ih (fun i => f i.succ)
    rw [V.tab] at he
    rw [V.tab,List.ofFn_succ,V.list,V.weight_pair,he]
    omega

def length (C : Named) := C.m + ∑ i, (C.name i).length

theorem input_length (C : Named) :
    C.length ≤ C.input.bits.length ∧ C.input.bits.length ≤ 48*C.length + 8 := by
  have a (i : Fin C.m) : (V.bit (C.active i)).weight ≤ 3 := by
    cases C.active i <;> simp [V.bit]
  have b (i : Fin (C.m*3)) :
      (C.name i).length ≤ (V.pair (key (C.name i)) (V.bit (C.sign i))).weight ∧
      (V.pair (key (C.name i)) (V.bit (C.sign i))).weight ≤ 9 + 5*(C.name i).length := by
    have ht := V.word_size (C.name i)
    cases C.sign i <;> simp [key,V.bit] <;> omega
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => a i)
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (b i).1)
  have hr := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (b i).2)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,← Finset.mul_sum] at hr hs
  simp only [V.weight_pair] at hl hr
  simp only [input,length,V.length_bits,V.weight_pair,V.weight_num,tab_length]
  omega

/-- This source permits arbitrary binary strings as names. The bound charges
    only for the clause count plus the total number of identifier bits. -/
theorem rank_one_gap (F : Type) [Field F] [Finite F] (w : ℕ) (enc : F ↪ (Fin w → Bool))
    (ε : ℝ) (he : 0 < ε) (hu : ε < 1) :
    ∃ (prog : Prog) (time : Budget), ∀ C : Named,
      (prog.run C.input).2 ≤ time.eval C.length ∧
      ∃ (N d : ℕ) (B : Fin d → Matrix (Fin N) (Fin N) F),
        (prog.run C.input).1 = dense enc B ∧
        1 < N ∧ 0 < d ∧ LinearIndependent F B ∧
        let L := Submodule.span F (Set.range B)
        (∃ Y ∈ L, Y ≠ 0) ∧
        (C.sat ↔ ∃ Y ∈ L, Y.rank = 1) ∧
        (¬C.sat → ∀ Y ∈ L, Y ≠ 0 → (N:ℝ)^(1-ε) < (Y.rank:ℝ)) := by
  let A := View.raw Named.input
  have ha : Can A (fun C => source C.instanceOf) := convert (C:=id) A.arg
  have hacc : Access inputs A instanceOf := ⟨ha.size,ha⟩
  obtain ⟨p,t,hp⟩ := HardRank.rank_one_gap F w enc ε he hu
  have hread : Can inputs (fun z => (p.run (source z)).1) :=
    ⟨p,fun _ => rfl,t,fun z => by simpa only [V.length_bits,inputs,View.raw] using (hp z).1⟩
  obtain ⟨g,hg,k,hk⟩ := hread.pull hacc
  let s : Budget := .plus (.times (.con 48) .var) (.con 8)
  refine ⟨g,s.subst k,fun C => ⟨?_,?_⟩⟩
  · rw [Budget.compose]
    apply (hk C).trans
    exact k.mono (by simpa only [V.length_bits,A,View.raw,s,Budget.eval] using (input_length C).2)
  · simp only [A,View.raw] at hg
    rw [C.equivalent.symm,hg C]
    exact (hp C.instanceOf).2

end
end HardRank.Named

#print axioms HardRank.Named.input_length
#print axioms HardRank.Named.rank_one_gap
