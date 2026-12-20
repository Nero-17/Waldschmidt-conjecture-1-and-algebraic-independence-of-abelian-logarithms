import Q484.Geometry.Chart
import Q484.Geometry.Galois
open CategoryTheory AlgebraicGeometry Q484.Geometry WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
namespace Q484.Height
noncomputable section
variable {L F : Type} [Field L] [Field F] [Algebra L F]

theorem hpSectionGalois (g : F ≃ₐ[L] F) {X : Scheme} (U : X.Opens) (s : Γ(X, U))
    (x : Spec (.of F) ⟶ X)
    (hx : ((galoisArrow g).left ≫ x) (⊥ : PrimeSpectrum F) ∈ U)
    (hx' : x (⊥ : PrimeSpectrum F) ∈ U) :
    sectionValue U s ((galoisArrow g).left ≫ x) hx = g (sectionValue U s x hx') := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := by
    intro y _
    change x y ∈ U
    rw [show y = (⊥ : PrimeSpectrum F) from Subsingleton.elim _ _]
    exact hx'
  have he := Scheme.Hom.appLE_comp_appLE (galoisArrow g).left x U ⊤ ⊤ h le_rfl
  have happ : (galoisArrow g).left.appLE ⊤ ⊤ le_rfl = (galoisArrow g).left.appTop :=
    Scheme.Hom.appLE_eq_app (galoisArrow g).left (U := ⊤)
  rw [happ] at he
  have hv := congrArg (fun f : Γ(X, U) ⟶ Γ(Spec (.of F), ⊤) =>
    (Scheme.ΓSpecIso (.of F)).hom (f s)) he.symm
  exact hv.trans (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g.toRingEquiv.toRingHom)) (x.appLE U ⊤ h s))

variable {B : Over (Spec (.of L))} [GrpObj B] [DecidableEq F]
local notation "Pts" => schemePoints B (Over.mk (fieldSpecMap L F))

open scoped Classical in
def hpSchemeAffine (W : WeierstrassCurve.Affine L) (U : B.left.Opens)
    (X Y : Γ(B.left, U))
    (ns : ∀ z : Pts, ∀ hz : z.toMul.left (⊥ : PrimeSpectrum F) ∈ U,
      (W.baseChange F).Nonsingular (sectionValue U X z.toMul.left hz)
        (sectionValue U Y z.toMul.left hz))
    (z : Pts) : Point (W.baseChange F) :=
  if hz : z.toMul.left (⊥ : PrimeSpectrum F) ∈ U then Point.some _ _ (ns z hz) else 0

theorem hpSchemeAffine_map (W : WeierstrassCurve.Affine L) (U : B.left.Opens)
    (X Y : Γ(B.left, U))
    (ns : ∀ z : Pts, ∀ hz : z.toMul.left (⊥ : PrimeSpectrum F) ∈ U,
      (W.baseChange F).Nonsingular (sectionValue U X z.toMul.left hz)
        (sectionValue U Y z.toMul.left hz))
    (g : F ≃ₐ[L] F) (z : Pts) :
    hpSchemeAffine W U X Y ns (g • z) =
      Point.map (W' := W) g.toAlgHom (hpSchemeAffine W U X Y ns z) := by
  have eq : (g • z).toMul.left (⊥ : PrimeSpectrum F) = z.toMul.left (⊥ : PrimeSpectrum F) :=
    congrArg (fun a : PrimeSpectrum F => z.toMul.left a)
      (Subsingleton.elim (α := PrimeSpectrum F) ((galoisArrow g).left (⊥ : PrimeSpectrum F)) _)
  unfold hpSchemeAffine
  by_cases hz : z.toMul.left (⊥ : PrimeSpectrum F) ∈ U
  · have hg : (g • z).toMul.left (⊥ : PrimeSpectrum F) ∈ U := eq.symm ▸ hz
    rw [dif_pos hg,dif_pos hz,Point.map_some]
    congr 1
    · exact hpSectionGalois g U X z.toMul.left hg hz
    · exact hpSectionGalois g U Y z.toMul.left hg hz
  · have hg : (g • z).toMul.left (⊥ : PrimeSpectrum F) ∉ U := eq.symm ▸ hz
    rw [dif_neg hg,dif_neg hz,map_zero]

#print axioms hpSchemeAffine_map
end
end Q484.Height
