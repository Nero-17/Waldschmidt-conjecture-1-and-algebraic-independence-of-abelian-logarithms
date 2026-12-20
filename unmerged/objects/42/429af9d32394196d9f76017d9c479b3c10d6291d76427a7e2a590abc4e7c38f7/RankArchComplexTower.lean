import Q484.HeightFull.MarkedArchProjected
import Q484.HeightFull.MarkedArchUniRealize
import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.MarkedComplexEmbed
import Q484.HeightFull.VectorCubicEquiv
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L : Type} [Field L] [Algebra L ℂ] {A : AbelianVariety L}

variable [NumberField L]
theorem rankArchComplexTower (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (data : MarkedArchClassical E e s c g₂)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j) :
    let proj := (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=ℂ) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let φ := u.trans ((markedTransport (markedComplexCurve (F:=L) g₂ g₃)).trans
      (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).symm)
    (∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 z hy = ![x,y,1]) ∧
    ∃ (lg : ((markedShort g₂ g₃).baseChange ℂ).Point → ℂ)
      (D : SigmaExtension ((markedShort g₂ g₃).baseChange ℂ).Point ℂ),
      (∀ a, uni (lg a) = complexPointEmbedding (markedShort g₂ g₃) ℂ a) ∧
      ∀ a b d, algebraMap ℂ ℂ ((D.μ a b d).toMul : ℂ) =
        sigmaMultiply data.S (lg a) (lg b) (lg d) := by
  intro proj move uni φ
  let m := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
  let f := markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)
  have hproj (z) : proj z = m (u (data.projC z)) := rfl
  have zeros (z) : data.S z = 0 ↔ proj z = 0 := by
    rw [hproj,map_eq_zero_iff _ m.injective,map_eq_zero_iff _ u.injective,data.hz]
  have aff := markedArchProjected E e s c g₂ g₃ data u rep
  have sur : Function.Surjective proj := m.surjective.comp (u.surjective.comp data.onto)
  constructor
  · intro z x y h eq
    obtain ⟨a,rfl⟩ := data.onto z
    have hx : proj a = f (.some x y h) := (f.symm_apply_eq.mp eq)
    have ha : data.S a ≠ 0 := by
      rw [Ne,zeros,hx,map_eq_zero_iff _ f.injective]
      intro h0
      cases h0
    obtain ⟨hy,hc⟩ := data.chart a (mt (data.hz a).mpr ha)
    obtain ⟨k,hk⟩ := aff a ha
    have hv := markedTransport_x (vectorGridShort (L:=ℂ) g₂ g₃) (.some x y h)
    have hw := markedTransport_y (vectorGridShort (L:=ℂ) g₂ g₃) (.some x y h)
    change markedX (f (.some x y h)) = x at hv
    change markedY (f (.some x y h)) = 2*y at hw
    change proj a = _ at hk
    rw [← hx,hk] at hv hw
    change data.X a = x at hv
    change 2 * (data.Y a / 2) = 2*y at hw
    exact ⟨hy,by rw [hc,hv,mul_left_cancel₀ two_ne_zero hw]⟩
  · exact markedArchUniRealize g₂ g₃ data.disc proj aff zeros data.h
      (fun z => (zeros z).symm.trans ((data.hz z).trans (data.exactness z))) data.ode sur ℂ

#print axioms rankArchComplexTower
end Q484.HeightFull
