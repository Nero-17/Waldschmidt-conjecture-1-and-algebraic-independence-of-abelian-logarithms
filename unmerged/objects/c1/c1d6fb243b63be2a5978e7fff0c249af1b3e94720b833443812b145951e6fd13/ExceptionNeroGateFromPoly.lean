import Q484.Crystal.ExceptionNeroGateFinalEven
import Q484.Crystal.ExceptionNeroPolarAll
namespace Q484.Crystal.NeroFirstCopy
open scoped Classical
open Finset MvPolynomial
variable {L I : Type} [Field L] [CharZero L] [Algebra L ℂ] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1800000

theorem gateFromPoly (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : w₀^2 = -3) (hbar : bar w₀ = -w₀)
    (F₀ : (I → NeroSL L) → L)
    (fixed : ∀ g, bar (F₀ (fun i => neroMateSL bar (g i))) = F₀ g)
    (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (hc : ∀ x, eval (neroCoordinates (fun i => neroGateCast (x i))) Q = algebraMap L ℂ (F₀ x))
    (signs : ∀ x y : I → NeroSL ℂ, (∀ i, (y i).val = (x i).val ∨ (y i).val = -(x i).val) →
      eval (neroCoordinates x) Q = eval (neroCoordinates y) Q) :
    ∃ d : I → ℕ, (∀ i, 0 < d i) ∧
    let n := ∑ i, 4*d i
    let B := neroModeMatrix (neroConcreteNormalize (neroConcreteP w₀))
      (neroConcreteNormalize (neroConcreteQ w₀))
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (word : J → Fin n → I × Fin 4)
      (Φ : J → (Fin n → Fin 2) → L),
      let w := doubleWord word
      let Ψ := doubleRow w₀ Φ (fun j => neroFlatMate bar (Φ j))
      (∀ j i, Fintype.card {s // (w j s).1 = i} = 4*d i) ∧
      (∀ j u, Ψ j u ≠ 0 → ∀ i,
        ((univ.filter fun t => (w j t).1 = i).filter fun t => u t = 0).card =
        ((univ.filter fun t => (w j t).1 = i).filter fun t => u t = 1).card) ∧
      ∃ (D : Type) (_ : Fintype D) (V : D → (Bool × J) × (Fin n → Fin 2) → L),
        (∃ j, gateRead w Ψ B (V j) = F₀) ∧
        (∀ j, ∃ P ∈ neroEvenProducts L (fun i => 3*d i), gateRead w Ψ B (V j) = F₀ * P) ∧
        ∀ W : Submodule L ((Bool × J) × (Fin n → Fin 2) → L), (∀ j, V j ∈ W) →
          (∀ g : I → NeroSL L, ∀ x, x ∈ W → firstAct w (fun i => (g i).val) x ∈ W) →
          ∀ i, Pi.single i 1 ∈ W := by
  let F := fun g : I → NeroSL ℂ => eval (neroCoordinates g) Q
  obtain ⟨Ω,fo,ℓ,c,d,t,k,ht,et,hk,eq⟩ :=
    exceptionNeroPolarExtract F (exceptionNeroPolarAll Q F (fun _ => rfl) signs)
  let D := fun i => d i + 1
  refine ⟨D,fun i => Nat.succ_pos _,?_⟩
  exact gateFinalEven bar hb w₀ hw hbar ℓ c D t k
    (fun a i => (ht a i).trans (Nat.le_succ _)) et hk F₀ fixed
    (fun x => (eq _).symm.trans (hc x)) Q (fun g => (eq g).symm)
#print axioms gateFromPoly
end Q484.Crystal.NeroFirstCopy
