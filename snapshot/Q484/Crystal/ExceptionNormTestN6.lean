import Q484.Crystal.ExceptionNormGateN6
import Q484.Crystal.ExceptionNormReadTestN6

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical
open Finset MvPolynomial
set_option maxHeartbeats 1800000

theorem normTestN6 {K : Type} [Field K] [CharZero K] (k L : Type) [Field k] [CharZero k]
    [Field L] [CharZero L] [Algebra L ℂ] [Algebra k K] [Algebra L K]
    [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K] [IsScalarTower ℚ L K]
    (bar : L ≃+* L) (hb : ∀ a, bar (bar a) = a)
    (w₀ : L) (hw : w₀^2 = -3) (hbar : bar w₀ = -w₀)
    {s : ℕ} (x : Fin s → NeroSL K) (read : normReadN6 bar w₀ x) :
    AlgebraicIndependent k (neroEvenCoordsN6 x) := by
  apply algebraicIndependent_iff.mpr
  intro f hz
  by_cases hs : s = 0
  · subst s
    have const : ∃ a : k, f = C a := by
      clear hz
      induction f using MvPolynomial.induction_on with
      | C a => exact ⟨a,rfl⟩
      | add _ _ hf hg =>
        obtain ⟨a,rfl⟩ := hf
        obtain ⟨b,rfl⟩ := hg
        exact ⟨a+b,(map_add _ _ _).symm⟩
      | mul_X _ i _ => exact Fin.elim0 i.1
    obtain ⟨a,rfl⟩ := const
    rw [aeval_C] at hz
    rw [(map_eq_zero_iff _ (algebraMap k K).injective).mp hz,map_zero]
  by_contra hn
  obtain ⟨d,hd,J,fj,dj,word,Φ,count,bal,D,fd,V,wit,zero,gen⟩ :=
    normGateN6 k L bar hb w₀ hw hbar x f hn hz
  let i : Fin s := ⟨0,Nat.pos_of_ne_zero hs⟩
  have lo : 2 ≤ ∑ j, 4*d j := by
    have hi := hd i
    exact le_trans (show 2 ≤ 4*d i by omega)
      (Finset.single_le_sum (f := fun j => 4*d j) (fun _ _ => Nat.zero_le _) (mem_univ i))
  obtain ⟨r,hr⟩ := read _ lo J word Φ ⟨d,hd,count⟩ bal D V wit gen
  exact hr (zero r)

#print axioms normTestN6
end Q484.Crystal.NeroFirstCopy
