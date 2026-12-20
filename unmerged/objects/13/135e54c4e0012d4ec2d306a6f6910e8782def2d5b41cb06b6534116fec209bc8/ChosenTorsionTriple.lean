import Q484.HeightFull.ChosenSignedPointFinite
import Q484.HeightFull.ChosenSignedPointIntegral
import Q484.HeightFull.ChosenSignedPointArch
import Q484.HeightFull.ChosenGeneratorEnvelope

namespace Q484.HeightGrid
open Q484.Signed.Direct Q484.Height Q484.Crystal Q484.CrystalFull
open scoped PeriodPair Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {k F : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [NumberField F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ} [NeZero N]
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (b : D.toAffine.Point → F)

def chosenTorsionTriple (T : D.toAffine.Point) : Fin 3 → F :=
  if T = 0 then 0 else
    let x := affineCoords E.toAffine (jetLabelPoint e T) false
    let y := affineCoords E.toAffine (jetLabelPoint e T) true
    ![b T,x+E.b₂/12,2*y+E.a₁*x+E.a₃]

theorem chosenTripleIntegral
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (law : JetModelSlopeLaw D E e b)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂)
    (h3 : IsIntegral ℤ E.a₃) (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (h₂ : IsIntegral ℤ E.b₂) (h₄ : IsIntegral ℤ E.b₄) (h₆ : IsIntegral ℤ E.b₆)
    (T : D.toAffine.Point) (ht : N • T = 0) (r : Fin 3) :
    IsIntegral ℤ (((12*N^4:ℕ):F) * chosenTorsionTriple D E e b T r) := by
  have hn : 0 < N := NeZero.pos N
  have hx (P : D.toAffine.Point) (hp : N • P = 0) (h : P ≠ 0) :
      IsIntegral ℤ ((N:F)^2 * affineCoords E.toAffine (jetLabelPoint e P) false) := by
    rw [jetLabelPoint_val e P hp]
    apply signed_torsion_x_integral E h1 h2 h3 h4 h6 N hn _ (e.symm ⟨P,hp⟩).property
    intro he
    have eq : e.symm ⟨P,hp⟩ = 0 := Subtype.ext he
    exact h (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  by_cases h : T = 0
  · simp [chosenTorsionTriple,h,isIntegral_zero]
  rw [chosenTorsionTriple, if_neg h]
  have a := signed_point_integral_fin D E e hn card b law h₂ h₄ h₆ hx T ht h
  fin_cases r
  · exact a 2
  · exact a 0
  · exact a 1

theorem chosenTripleArch [DecidableEq ℂ]
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (law : JetModelSlopeLaw D E e b)
    (j : F →+* ℂ) (L : PeriodPair)
    (π : ℂ →+ (E.map j).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z ∉ L.lattice,
      ℘[L] z = affineCoords (E.map j).toAffine (π z) false + (E.map j).b₂/12 ∧
      ℘'[L] z = 2*affineCoords (E.map j).toAffine (π z) true +
        (E.map j).a₁*affineCoords (E.map j).toAffine (π z) false + (E.map j).a₃)
    (surj : Function.Surjective π)
    {C : ℝ} (hc : 1 ≤ C) (bd : ∀ N : ℕ, 0 < N → ∀ z ∉ L.lattice, N • z ∈ L.lattice →
      ‖℘[L] z‖ ≤ (C*N)^2 ∧ ‖℘'[L] z‖ ≤ (C*N)^3)
    (T : D.toAffine.Point) (ht : N • T = 0) (r : Fin 3) :
    ‖j (chosenTorsionTriple D E e b T r)‖ ≤ 2*(C*N)^3 := by
  by_cases h : T = 0
  · simp only [chosenTorsionTriple,h,if_true,Pi.zero_apply,map_zero,norm_zero]
    have : 0 ≤ C := zero_le_one.trans hc
    positivity
  rw [chosenTorsionTriple, if_neg h]
  have a := signed_point_arch_fin D E e (NeZero.pos N) card j L π ker coord surj b law hc bd T ht h
  fin_cases r
  · exact a 2
  · exact a 0
  · exact a 1

#print axioms chosenTripleIntegral
#print axioms chosenTripleArch
end
end Q484.HeightGrid
