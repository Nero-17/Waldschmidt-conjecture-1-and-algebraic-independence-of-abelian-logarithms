import Q484.SingleCrystal.ChainWindowChart
namespace Q484.HeightFull.MarkedArchClassical
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height
open scoped CategoryTheory.MonObj Classical
variable {L I : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {J : I → Type} [∀ i, Fintype (Labels J i)]
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    {g₃ : L}
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (M : ∀ i, J i → (markedShort g₂ g₃).Point)
    (affine : ∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ proj z = 0)
    (nx : ∀ i j, markedX (M i j) ≠ 0) (ny : ∀ i j, markedY (M i j) ≠ 0)
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem windowLogChart (surj : Function.Surjective proj) (hX : data.X = FW.wp data.periods)
    (dlmf : DlmfZetaPrime) (compact : FW.RainerCompact data.periods)
    (free : ∀ i, LinearIndependent ℤ (M i))
    (F : Type) [Field F] [CharZero F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ] :
    let D := data.markedLogChart hζ proj lg law M affine zeros nx ny
    let lift := (markedTransport (vectorGridShort (L:=F) g₂ g₃)).symm.toAddMonoidHom.comp
      (markedMapPoint (algebraMap L F) g₂ g₃)
    ∃ C : ∀ i, WindowChart D data.periods data.Λ data.quasi i (markedShort g₂ g₃) F,
      (∀ i j, (C (.inl i)).u (D.q (.inl i) j) = complexPointEmbedding (markedShort g₂ g₃) F (lift (M i j))) ∧
      (∀ i, LinearIndependent ℤ (fun j => proj (D.q i j))) ∧
      (∀ i j, algebraMap L ℂ (marks (fun i j => markedY (M i j)) i j) = D.Y (D.q i j)) := by
  intro D lift
  obtain ⟨hs,hY,hi,_,hemb⟩ := data.markedLogChart_spec hζ proj lg law M affine zeros nx ny free
  exact ⟨fun i => data.windowChart D rfl rfl hX rfl rfl dlmf compact i (hs i) proj affine zeros surj F,
    hemb F,hi,hY⟩

#print axioms windowLogChart
end Q484.HeightFull.MarkedArchClassical

