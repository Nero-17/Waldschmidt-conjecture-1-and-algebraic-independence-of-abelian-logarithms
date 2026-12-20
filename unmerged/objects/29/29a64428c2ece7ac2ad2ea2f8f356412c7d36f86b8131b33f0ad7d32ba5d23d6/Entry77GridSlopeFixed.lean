import Q484.Katz.Entry77GridBasisMatched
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
theorem entry77GridSlopeFixed [Algebra F ℂ] [Algebra F K] [IsScalarTower L F ℂ] [CharZero F] [DecidableEq F]
    (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (W : WeierstrassCurve.Affine L) (aff : A.pointsOver F ≃+ (W.baseChange F).Point)
    (ha : Nat.card (killedBy N (W.baseChange F).Point) = N^2) (inj : Function.Injective data.Λ)
    (D : WeierstrassCurve R) (U : WeierstrassCurve K)
    (f : killedBy N U.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (b : D.toAffine.Point → K) (law : JetModelSlopeLaw D U f b)
    (vC : ℂ →+ ((W.baseChange F).baseChange ℂ).Point)
    (sur : Function.Surjective vC) (ker : ∀ z, vC z = 0 ↔ ∃ a, data.Λ a = z)
    (chart : ∀ z, data.S z ≠ 0 → ∃ h, vC z = .some (data.X z) (data.Y z/2) h)
    [U.IsElliptic] [((W.baseChange F).baseChange K).IsElliptic]
    (h1 : ((W.baseChange F).baseChange K).a₁ = 0) (h2 : ((W.baseChange F).baseChange K).a₂ = 0) (h3 : ((W.baseChange F).baseChange K).a₃ = 0)
    (h4 : ((W.baseChange F).baseChange K).a₄ = -U.c₄/48) (h6 : ((W.baseChange F).baseChange K).a₆ = -U.c₆/864)
    {d : ℕ} (h : Fin d ≃ Letter Unit)
    (A₀ : Frame ℂ) (V₀ : Unit → Frame ℂ)
    (hΛ₀ : data.Λ (1,0) = 2 * Real.pi * Complex.I * A₀⁻¹ 0 0)
    (hΛ₁ : data.Λ (0,1) = 2 * Real.pi * Complex.I * A₀⁻¹ 0 1)
    (hq₀ : data.quasi (1,0) = 2 * Real.pi * Complex.I * A₀⁻¹ 1 0)
    (hq₁ : data.quasi (0,1) = 2 * Real.pi * Complex.I * A₀⁻¹ 1 1)
    (C : Entry77Axes → EllipticChart Entry77Labels)
    (hz : ∀ i, (C (none,i)).ζ = data.ζ)
    (hS : ∀ i, (C (none,i)).S = data.S)

    (hX : ∀ i, (C (none,i)).X = data.X)
    (hY : ∀ i, (C (none,i)).Y = data.Y) :
    ∃ basis : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point,
      ∀ (x : Multiplicative (Fin (d+1) → ZMod N)) (w : Values (F:=F) Entry77Labels),
      GridManyValues (algebraMap F ℂ) w (periodForms (manyPairIndex h) (manyPairPeriod h A₀ V₀)
        (fun _ => false)) C (entry77GridArg x) →
      let P := fun i => basis (entry77GridColumn h x.toAdd (none,i))
      (∀ i, (P i).val ≠ 0) ∧
      (∀ i, algebraMap F K (w.W (none,i)) = affineCoords U.toAffine (P i).val false + U.b₂/12) ∧
      (∀ i, algebraMap F K (w.W' (none,i)) = 2*affineCoords U.toAffine (P i).val true +
        U.a₁*affineCoords U.toAffine (P i).val false + U.a₃) ∧
      (∀ i, algebraMap F K (w.B (none,i)) = b (f (P i)).val) := by
  have hk : Nat.card (killedBy N U.toAffine.Point) = N^2 :=
    (Nat.card_congr f.toEquiv).trans card

  obtain ⟨basis,hb⟩ := entry77GridBasis W U h1 h2 h3 h4 h6 vC data.Λ sur inj ker N ha hk
  refine ⟨basis,?_⟩
  intro x w grid P
  have all (i : Fin 2) :
      (P i).val ≠ 0 ∧
      algebraMap F K (w.W (none,i)) = affineCoords U.toAffine (P i).val false + U.b₂/12 ∧
      algebraMap F K (w.W' (none,i)) = 2*affineCoords U.toAffine (P i).val true +
        U.a₁*affineCoords U.toAffine (P i).val false + U.a₃ ∧
      algebraMap F K (w.B (none,i)) = b (f (P i)).val := by
    let t := entry77GridColumn h x.toAdd (none,i)
    let a : ℤ × ℤ := ((t 0).val,(t 1).val)
    have he : ![(a.1 : ZMod N),(a.2 : ZMod N)] = t := by
      funext j
      fin_cases j <;> simp [a]
    have pair := entry77GridShiftColumn h A₀ V₀ x (none,i)
    have z := pair.1.trans (entry77GridDivided A₀ data.Λ hΛ₀ hΛ₁ t)
    have u := pair.2.trans (entry77GridDividedOne A₀ data.quasi hq₀ hq₁ t)
    have reg := grid.regular (none,i)
    rw [hS i] at reg
    have nt : t ≠ 0 := by
      intro h0
      rw [z,h0] at reg
      simp only [Pi.zero_apply,ZMod.val_zero,Nat.cast_zero] at reg
      change data.S ((N : ℚ)⁻¹ • data.Λ (0 : ℤ × ℤ)) ≠ 0 at reg
      rw [map_zero,smul_zero] at reg
      exact reg ((data.hz _).mpr (map_zero _))
    have np : (P i).val ≠ 0 := fun eq =>
      ((map_ne_zero_iff _ basis.injective).mpr nt) (Subtype.ext eq)
    obtain ⟨r,s',hr,hs'⟩ := hb t nt
    rw [← z] at hr
    obtain ⟨hx,hy⟩ := entry77GridShort (algebraMap F ℂ) vC data.S data.X data.Y chart _ reg r s' hr
    have hw := grid.wp (none,i)
    have hw' := grid.wp' (none,i)
    change algebraMap F ℂ _ = (C (none,i)).X _ at hw
    change algebraMap F ℂ _ = (C (none,i)).Y _ at hw'
    rw [hX i] at hw
    rw [hY i] at hw'
    have eqx := (algebraMap F ℂ).injective (hw.trans hx)
    have eqy := (algebraMap F ℂ).injective (hw'.trans hy)
    rw [eqx,eqy]
    obtain ⟨ex,ey⟩ := entry77GridLong (algebraMap F K) U _ h1 h2 h3 h4 h6 (P i).val r s' hs'
    refine ⟨np,ex,ey,?_⟩
    have out := entry77GridSlopeBasis E e s c g₂ data (IsScalarTower.toAlgHom L F ℂ) k deg hc hs
      (W.baseChange F) aff ha inj (algebraMap F K) D U f card b law vC chart _
      h1 h2 h3 h4 h6 basis hb grid (none,i) (hz i) a (by rw [he]; exact nt) (Prod.ext z u)
    rw [he] at out
    exact out
  exact ⟨fun i => (all i).1,fun i => (all i).2.1,fun i => (all i).2.2.1,fun i => (all i).2.2.2⟩
#print axioms entry77GridSlopeFixed
end
end Q484.Katz
