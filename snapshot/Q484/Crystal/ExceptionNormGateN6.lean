import Q484.Crystal.ExceptionNormSourceN6
import Q484.Crystal.ExceptionNeroGateFromPoly
import Q484.Crystal.ExceptionNeroReadZero

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical
open Finset MvPolynomial
set_option maxHeartbeats 1800000

theorem normGateN6 {K : Type} [Field K] [CharZero K] (k L : Type) [Field k] [CharZero k]
    [Field L] [CharZero L] [Algebra L ℂ] [Algebra k K] [Algebra L K]
    [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K] [IsScalarTower ℚ L K]
    (bar : L ≃+* L) (hb : ∀ a, bar (bar a) = a)
    (w₀ : L) (hw : w₀^2 = -3) (hbar : bar w₀ = -w₀)
    {s : ℕ} (x : Fin s → NeroSL K) (f : MvPolynomial (Fin s × Fin 3) k)
    (hn : f ≠ 0) (hz : aeval (neroEvenCoordsN6 x) f = 0) :
    ∃ d : Fin s → ℕ, (∀ i, 0 < d i) ∧
    let n := ∑ i, 4*d i
    let B := neroModeMatrix (neroConcreteNormalize (neroConcreteP w₀))
      (neroConcreteNormalize (neroConcreteQ w₀))
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (word : J → Fin n → Fin s × Fin 4)
      (Φ : J → (Fin n → Fin 2) → L),
      let w := doubleWord word
      let Ψ := doubleRow w₀ Φ (fun j => neroFlatMate bar (Φ j))
      (∀ j i, Fintype.card {t // (w j t).1 = i} = 4*d i) ∧
      (∀ j u, Ψ j u ≠ 0 → ∀ i,
        ((univ.filter fun t => (w j t).1 = i).filter fun t => u t = 0).card =
        ((univ.filter fun t => (w j t).1 = i).filter fun t => u t = 1).card) ∧
      ∃ (D : Type) (_ : Fintype D) (V : D → (Bool × J) × (Fin n → Fin 2) → L),
        (∃ Y r, gateRead w Ψ B (V r) Y ≠ 0) ∧
        (∀ r, (∑ j, ∑ a, algebraMap L K (Ψ j a) * (localTensor w
          (fun l => (B l.2).map (algebraMap L K) * (x l.1).val) j).mulVec
          (fun b => algebraMap L K (V r (j,b))) a) = 0) ∧
        ∀ W : Submodule L ((Bool × J) × (Fin n → Fin 2) → L), (∀ j, V j ∈ W) →
          (∀ g : Fin s → NeroSL L, ∀ y, y ∈ W → firstAct w (fun i => (g i).val) y ∈ W) →
          ∀ i, Pi.single i 1 ∈ W := by
  obtain ⟨P,fixed,⟨Y,hY⟩,zero,hc,signs⟩ := exceptionNormSourceN6 k L bar hb x f hn hz
  let F := fun g : Fin s → NeroSL L => eval (neroNormCoordinatesN6 g) P
  obtain ⟨d,hd,J,fj,dj,word,Φ,count,bal,D,fd,V,⟨r,hr⟩,mult,gen⟩ :=
    gateFromPoly bar hb w₀ hw hbar F fixed (MvPolynomial.map (algebraMap L ℂ) P) hc signs
  refine ⟨d,hd,J,fj,dj,word,Φ,count,bal,D,fd,V,⟨Y,r,?_⟩,?_,gen⟩
  · rw [hr]
    exact hY
  · intro i
    obtain ⟨R,hR,eq⟩ := mult i
    exact gateReadZero _ _ _ (V i) (fun j => 3*d j) F R hR eq P (fun _ => rfl)
      (algebraMap L K) x zero

#print axioms normGateN6
end Q484.Crystal.NeroFirstCopy
