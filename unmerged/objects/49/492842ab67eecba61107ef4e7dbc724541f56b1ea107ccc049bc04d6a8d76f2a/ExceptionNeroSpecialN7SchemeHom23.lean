import Q484.Crystal.ExceptionNeroTraceAtlas
import Q484.Unnumbered.TranslateConstantGlueN6

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Filter MvPolynomial WeierstrassCurve.Affine
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V : WeierstrassCurve.Affine L} [V.IsElliptic]
    (A : Over (Spec (.of L))) [GrpObj A]
    [LocallyOfFiniteType A.hom] [IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceSchemeHom23
    (B : Over (Spec (.of L))) [GrpObj B] [LocallyOfFiniteType B.hom] [IsSeparated B.hom]
    {W : WeierstrassCurve.Affine L} [W.IsElliptic]
    (points : (T ⟶ A) ≃* Multiplicative V.Point)
    (target : (T ⟶ B) ≃* Multiplicative W.Point)
    (chart : ∀ (P Q : Bool → MvPolynomial Bool L)
      (U : Set V.Point), U ∈ cofinite →
      (∀ t ∈ U, ∀ b, eval (affineCoords V t) (Q b) ≠ 0) →
      (∀ t ∈ U, ∃ y : W.Point, y ≠ 0 ∧ ∀ b,
        eval (affineCoords V t) (P b) / eval (affineCoords V t) (Q b) = affineCoords W y b) →
      ∃ (D : A.left.Opens) (_ : (D : Set A.left).Nonempty)
        (g : Over.mk (D.ι ≫ A.hom) ⟶ B),
        ∀ p : T ⟶ Over.mk (D.ι ≫ A.hom),
          let t := (points (p ≫ Over.homMk D.ι rfl)).toAdd
          t ∈ U ∧ ∀ y : W.Point, y ≠ 0 → (∀ b,
            eval (affineCoords V t) (P b) / eval (affineCoords V t) (Q b) = affineCoords W y b) →
              (target (p ≫ g)).toAdd = y)
    (s : V.Point →+ W.Point) (inj : Function.Injective s) (rat : TraceRationalMap s) :
    ∃ F : A ⟶ B, ∀ x : T ⟶ A, (target (x ≫ F)).toAdd = s (points x).toAdd := by
  classical
  obtain ⟨P,Q,hpq⟩ := rat
  have ne : ∀ᶠ z : V.Point in cofinite, z ≠ 0 := by
    change {z : V.Point | ¬ z ≠ 0}.Finite
    simpa using Set.finite_singleton (0 : V.Point)
  let U := {t : V.Point | s t ≠ 0 ∧ ∀ b, eval (affineCoords V t) (Q b) ≠ 0 ∧
    eval (affineCoords V t) (P b) / eval (affineCoords V t) (Q b) = affineCoords W (s t) b}
  have ns : ∀ᶠ z : V.Point in cofinite, s z ≠ 0 := by
    filter_upwards [ne] with z hz hs
    exact hz (inj (hs.trans (map_zero s).symm))
  have hu : U ∈ cofinite := ns.and hpq
  obtain ⟨D, hd, g, hg⟩ := chart P Q U hu (fun _ h b => (h.2 b).1)
    (fun t h => ⟨s t,h.1,fun b => (h.2 b).2⟩)
  let r : (T ⟶ A) →* (T ⟶ B) :=
    target.symm.toMonoidHom.comp (s.toMultiplicative.comp points.toMonoidHom)
  have hr (x : T ⟶ A) : (target (r x)).toAdd = s (points x).toAdd := by
    simp [r]
  have values (p : T ⟶ Over.mk (D.ι ≫ A.hom)) :
      p ≫ g = r (p ≫ Over.homMk D.ι rfl) * 1 := by
    rw [_root_.mul_one]
    apply target.injective
    apply Multiplicative.toAdd.injective
    rw [hr]
    exact (hg p).2 _ (hg p).1.1 (fun b => ((hg p).1.2 b).2)
  obtain ⟨F,hF⟩ := Q484.Unnumbered.translateConstantGlueN6 A B D hd r 1 g values
  exact ⟨F, fun x => by rw [hF, hr]⟩

#print axioms traceSchemeHom23
end Q484.Crystal.NeroFirstCopy

