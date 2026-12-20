import Q484.HeightFull.ChosenPointDerivative
namespace Q484.HeightGrid
open Q484.Crystal MvPolynomial
noncomputable section
open scoped Classical
variable {I J F : Type} [Field F] [DecidableEq (Col I J)]

abbrev ChosenGenerator (I J : Type) := Unit ⊕ ((I ⊕ (Fin 2 ⊕ Fin 2)) × Fin 3) ⊕ (J × Bool)

def chosenAxis (i : I ⊕ (Fin 2 ⊕ Fin 2)) (a : Fin 2) : Col I J :=
  i.elim (fun j => .log j a) (Sum.elim (fun j => .moving a j) (fun j => .fixed a j))

def chosenFactor (n : F) : I ⊕ (Fin 2 ⊕ Fin 2) → F :=
  Sum.elim (fun _ => -n) (fun _ => 1)

def chosenGeneratorField (n g₂ : F) (s : Col I J) :
    ChosenGenerator I J → MvPolynomial (ChosenGenerator I J) F
  | .inl _ => if s = .scalar then 1 else 0
  | .inr (.inl (i,r)) =>
    let a := if s = chosenAxis i 0 then C (chosenFactor n i) else 0
    let b := if s = chosenAxis i 1 then C (chosenFactor n i) else 0
    ![b + X (.inr (.inl (i,1))) * a, X (.inr (.inl (i,2))) * a,
      (C 6 * X (.inr (.inl (i,1)))^2 - C (g₂/2)) * a] r
  | .inr (.inr (j,sign)) => if s = .center j then
      C (if sign then -n else n) * X (.inr (.inr (j,sign))) else 0

variable [Fintype (Col I J)]

def chosenGeneratorVelocity (n g₂ : ℂ) (u : Col I J → ℂ) (x : ChosenGenerator I J → ℂ) :
    ChosenGenerator I J → ℂ
  | .inl _ => u .scalar
  | .inr (.inl (i,r)) =>
    let a := chosenFactor n i * u (chosenAxis i 0)
    let b := chosenFactor n i * u (chosenAxis i 1)
    ![b + x (.inr (.inl (i,1))) * a, x (.inr (.inl (i,2))) * a,
      (6 * x (.inr (.inl (i,1)))^2 - g₂/2) * a] r
  | .inr (.inr (j,sign)) => (if sign then -n else n) * u (.center j) * x (.inr (.inr (j,sign)))

theorem chosenGeneratorField_eval (φ : F →+* ℂ) (n g₂ : F) (u : Col I J → ℂ)
    (x : ChosenGenerator I J → ℂ) (j : ChosenGenerator I J) :
    (∑ s, u s * eval x (MvPolynomial.map φ (chosenGeneratorField n g₂ s j))) =
      chosenGeneratorVelocity (φ n) (φ g₂) u x j := by
  have hf (i : I ⊕ (Fin 2 ⊕ Fin 2)) : φ (chosenFactor n i) = chosenFactor (φ n) i := by
    cases i <;> simp [chosenFactor]
  have hi (p : Prop) [Decidable p] (a : MvPolynomial (ChosenGenerator I J) F) :
      eval x (MvPolynomial.map φ (if p then a else 0)) =
      if p then eval x (MvPolynomial.map φ a) else 0 := by split <;> simp
  rcases j with _ | (⟨i,r⟩|⟨j,b⟩)
  · simp [chosenGeneratorField,chosenGeneratorVelocity,hi, mul_ite]
  · fin_cases r <;>
      simp [chosenGeneratorField,chosenGeneratorVelocity,hi,mul_ite, mul_add,
        Finset.sum_add_distrib,hf,map_ofNat] <;> ring
  · cases b <;> simp [chosenGeneratorField,chosenGeneratorVelocity,hi,mul_ite] <;> ring

#print axioms chosenGeneratorField_eval
end
end Q484.HeightGrid
