import Q484.Katz.Entry77GridSlopeBasis
import Q484.Katz.Entry77GridDividedOne
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.Mixed Q484.FourierCut
namespace Q484.Katz
open Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)
    {N : ℕ} [NeZero N] (τ : F →ₐ[L] ℂ)

variable (k : Fin E.degree)

variable {K R : Type} [Field K] [DecidableEq K] [CharZero K] [Field R] [DecidableEq R]

include k in
theorem entry77GridSlopeColumn [CharZero F] [DecidableEq F]
    (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (W : WeierstrassCurve.Affine F) (aff : A.pointsOver F ≃+ W.Point)
    (ha : Nat.card (killedBy N W.Point) = N^2) (inj : Function.Injective data.Λ)
    (σ : F →+* K) (D : WeierstrassCurve R) (U : WeierstrassCurve K)
    (f : killedBy N U.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (b : D.toAffine.Point → K) (law : JetModelSlopeLaw D U f b)
    {V : WeierstrassCurve.Affine ℂ} (vC : ℂ →+ V.Point)
    (chart : ∀ z, data.S z ≠ 0 → ∃ h, vC z = .some (data.X z) (data.Y z/2) h)
    (H : WeierstrassCurve.Affine K) [U.IsElliptic] [H.IsElliptic]
    (h1 : H.a₁ = 0) (h2 : H.a₂ = 0) (h3 : H.a₃ = 0)
    (h4 : H.a₄ = -U.c₄/48) (h6 : H.a₆ = -U.c₆/864)
    (basis : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point)
    (hb : ∀ t, t ≠ 0 → ∃ x y : F,
        (∃ h, vC ((N : ℚ)⁻¹ • data.Λ ((t 0).val,(t 1).val)) =
          .some (τ x) (τ y) h) ∧
        (∃ h, gridModelEquiv U.toAffine H h1 h2 h3 h4 h6 (basis t).val =
          .some (σ x) (σ y) h))

    {d : ℕ} (h : Fin d ≃ Letter Unit)
    (A₀ : Frame ℂ) (V₀ : Unit → Frame ℂ)
    (hΛ₀ : data.Λ (1,0) = 2 * Real.pi * Complex.I * (V₀ ())⁻¹ 0 0)
    (hΛ₁ : data.Λ (0,1) = 2 * Real.pi * Complex.I * (V₀ ())⁻¹ 0 1)
    (hq₀ : data.quasi (1,0) = 2 * Real.pi * Complex.I * (V₀ ())⁻¹ 1 0)
    (hq₁ : data.quasi (0,1) = 2 * Real.pi * Complex.I * (V₀ ())⁻¹ 1 1)
    (C : Entry77Axes → EllipticChart Entry77Labels)
    (hz : ∀ i, (C (some (),i)).ζ = data.ζ)
    (hS : ∀ i, (C (some (),i)).S = data.S)
    (x : Multiplicative (Fin (d+1) → ZMod N)) (w : Values (F:=F) Entry77Labels)
    (grid : GridManyValues τ.toRingHom w (periodForms (manyPairIndex h) (manyPairPeriod h A₀ V₀)
        (fun _ => false)) C (entry77GridArg x)) :
    ∀ i, σ (w.B (some (),i)) = b (f (basis (entry77GridColumn h x.toAdd (some (),i)))).val := by
  intro i
  let t := entry77GridColumn h x.toAdd (some (),i)
  let a : ℤ × ℤ := ((t 0).val,(t 1).val)
  have he : ![(a.1 : ZMod N),(a.2 : ZMod N)] = t := by
    funext j
    fin_cases j <;> simp [a]
  have pair := entry77GridShiftColumn h A₀ V₀ x (some (),i)
  have z := pair.1.trans (entry77GridDivided (V₀ ()) data.Λ hΛ₀ hΛ₁ t)
  have u := pair.2.trans (entry77GridDividedOne (V₀ ()) data.quasi hq₀ hq₁ t)
  have nt : t ≠ 0 := by
    intro h0
    have reg := grid.regular (some (),i)
    rw [hS i,z,h0] at reg
    simp only [Pi.zero_apply,ZMod.val_zero,Nat.cast_zero] at reg
    change data.S ((N : ℚ)⁻¹ • data.Λ (0 : ℤ × ℤ)) ≠ 0 at reg
    rw [map_zero,smul_zero] at reg
    exact reg ((data.hz _).mpr (map_zero _))
  have out := entry77GridSlopeBasis E e s c g₂ data τ k deg hc hs W aff ha inj σ D U f card b law
    vC chart H h1 h2 h3 h4 h6 basis hb grid (some (),i) (hz i) a (by rw [he]; exact nt) (Prod.ext z u)
  rw [he] at out
  exact out
#print axioms entry77GridSlopeColumn
end
end Q484.Katz

