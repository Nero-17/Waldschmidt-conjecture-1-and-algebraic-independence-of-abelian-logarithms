import JMapSevenN9FWProductTransport
import N9FWGeometricConnected
import Q484.HeightFull.ActionRankProperPower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192

section
variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

noncomputable def n9FWActualAbelian : AbelianVariety L where
  variety := fwRepresentedBase A s k
  group := fwRepresentedGroup A s k
  comm := fwRepresentedComm A s k
  smooth := by
    haveI : Smooth (incidencePower (Fin k) A.variety).hom :=
      Q484.Height.goodLineFanProperty (@Smooth.{0}) (fun _ => by intros; infer_instance)
        (Pi.π (fun _ : Fin k => A.variety))
        (limit.isLimit (Discrete.functor (fun _ : Fin k => A.variety)))
        (fun _ => by infer_instance)
    change Smooth (pullback.snd (incidencePower (Fin k) A.variety).hom s)
    infer_instance
  proper := by
    haveI : IsProper (incidencePower (Fin k) A.variety).hom :=
      Q484.HeightFull.actionRankProperPower A.variety (Fin k)
    change IsProper (pullback.snd (incidencePower (Fin k) A.variety).hom s)
    infer_instance
  connected := fwGeometricConnected A s k

end

variable {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem n9_fw_abelian_specialization (W : Set (fwBase A s k)) (a : ℕ)
    (hw : IsClosed W) (hi : IsIrreducible W) (hd : topologicalKrullDim W = a)
    (fw : ∀ (B : AbelianVariety L) (Z : Over (Spec (.of L))) (j : Z ⟶ B.variety)
      (d : ℕ), Mono j → IsClosedImmersion j.left → AlgebraicGeometry.IsReduced Z.left →
      IrreducibleSpace Z.left → topologicalKrullDim Z.left = d →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : fieldSource L ⟶ B.variety,
        ∃ T : Finset (fieldSource L ⟶ B.variety),
          (∀ x, x ∈ T ↔ (∃ z : fieldSource L ⟶ Z, z ≫ j = x) ∧
            ∃ v : fieldSource L ⟶ B.variety, v^N = 1 ∧ x = b * v) ∧ T.card ≤ C * N^(2*d)) :
    letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
    letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
    let e := (fwPointEquiv A s k).symm.trans (fwProductEquiv A s k)
    (n9FWActualAbelian A s k).variety = fwRepresentedBase A s k ∧
    (e 1 = 1 ∧ (∀ x y, e (x*y) = e x * e y) ∧ (∀ x, e x⁻¹ = (e x)⁻¹) ∧
      (∀ x (N : ℕ), e (x^N) = (e x)^N) ∧
      ∀ (N : ℕ) u, (fwPointEquiv A s k u)^N =
        fwPointEquiv A s k (fwProductPow A s k N u)) ∧
    ∃ C : ℕ, (k = 0 → C = 1) ∧ ∀ N : ℕ, 0 < N →
      ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
        ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
          (∀ x, x ∈ T ↔ fwProductPow A s k N x = fwProductPow A s k N b ∧
            fwEval A s k (fwProductEquiv A s k x) ∈ W) ∧ T.card ≤ C * N^(2*a) := by
  letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
  letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
  refine ⟨rfl,fwPowerActual A s k,?_⟩
  let B := fwRepresentedBase A s k
  let I := vanishingIdeal (X := fwBase A s k) ⟨W,hw⟩
  let Z := Over.mk (I.subschemeι ≫ B.hom)
  let j : Z ⟶ B := Over.homMk I.subschemeι rfl
  exact n9_fw_product_transport A s k W a hw hi hd
    (fun mono closed red irr dim _range =>
      fw (n9FWActualAbelian A s k) Z j a mono closed red irr dim)

#print axioms n9FWActualAbelian
#print axioms n9_fw_abelian_specialization
end Q484.Local
