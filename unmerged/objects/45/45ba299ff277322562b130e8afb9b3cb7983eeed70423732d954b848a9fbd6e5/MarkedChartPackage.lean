import Q484.HeightComplex.MarkedEllipticChart
import Q484.HeightFull.MarkedLabelsFree
import Q484.HeightComplex.MarkedSigmaAdd
namespace Q484.HeightFull.MarkedArchClassical
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height
open scoped CategoryTheory.MonObj Classical
variable {L I : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {J : I → Type}

    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    {g₃ : L}
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (M : ∀ i, J i → (markedShort g₂ g₃).Point)
    (affine : ∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ proj z = 0)
    (nx : ∀ i j, markedX (M i j) ≠ 0) (ny : ∀ i j, markedY (M i j) ≠ 0)

set_option maxHeartbeats 3500000

noncomputable def markedLogChart : EllipticChart (Labels J) :=
  let h := markedChartLog proj lg law M affine zeros nx ny
  data.markedChart (marks (fun i j => lg (M i j))) (fun i j => (h i j).1)
    (fun i j => (h i j).2.1) (fun i j => (h i j).2.2.1) hζ

theorem markedLogChart_spec (free : ∀ i, LinearIndependent ℤ (M i)) :
    let D := data.markedLogChart hζ proj lg law M affine zeros nx ny
    let y := marks (fun i j => markedY (M i j))
    (∀ i j, D.s i j = -2 * D.X (D.q i j) / D.Y (D.q i j)) ∧
    (∀ i j, algebraMap L ℂ (y i j) = D.Y (D.q i j)) ∧
    (∀ i, LinearIndependent ℤ (fun j => proj (D.q i j))) ∧
    (∀ i j z, D.S z ≠ 0 → (D.X z - D.X (D.q i j)) * (D.S z * D.S (D.q i j))^2 =
      -(D.S (z + D.q i j) * D.S (z - D.q i j))) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ],
      let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
      let uni := move.symm.toAddMonoidHom.comp proj
      let lift := (markedTransport (vectorGridShort (L:=F) g₂ g₃)).symm.toAddMonoidHom.comp
        (markedMapPoint (algebraMap L F) g₂ g₃)
      ∀ i j, uni (D.q (.inl i) j) = complexPointEmbedding (markedShort g₂ g₃) F (lift (M i j)) := by
  intro D y
  refine ⟨fun _ _ => rfl,fun i j => (markedChartLog proj lg law M affine zeros nx ny i j).2.2.2,
    ?_,fun i j => Q484.HeightComplex.markedSigmaAdd data.disc (D.hq i j),?_⟩
  · exact markedLabelsFree M free (markedMapPoint (algebraMap L ℂ) g₂ g₃)
      (markedMapPoint_injective _ _ _) (fun i j => lg (M i j)) proj (fun i j => law _)
  · intro F _ _ _ _ _
    exact markedChartEmbed proj lg law M F

#print axioms markedLogChart_spec
end Q484.HeightFull.MarkedArchClassical
