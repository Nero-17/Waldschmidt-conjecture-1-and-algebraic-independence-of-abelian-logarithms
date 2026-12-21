import Q484.HeightFull.GridNaturalValues
import Q484.HeightFull.GridOrbitVector
import Q484.HeightComplex.SchemeGridBase
import Q484.HeightComplex.SchemeGridAffine
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height.MarkedProjection
open Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods Q484.Crystal Q484.Mixed ComplexFactor Q484.FourierCut
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {I : Type} [LinearOrder I] {n N : ℕ} [NeZero N]
    {G₀ B₀ : Over (Spec (.of K))} [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (datum : MarkedProjectionData G₀ B₀ L (upperMarks (I := I)))
local notation "U" => schemePoints G₀ (Over.mk (fieldSpecMap K L))
local notation "H" => schemePoints B₀ (Over.mk (fieldSpecMap K L))
local notation "W" => datum.curve
local notation "basePt" => datum.base
local notation "mark" => datum.marks
local notation "Pt" => Point (datum.curve.baseChange L)
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local notation "Lab" => Labels (upperMarks (I := I))

local notation "G" => Multiplicative (Fin n → ZMod N)

theorem gridLiftValues (E : EllipticChart Lab)
    (f : Col I (PairIndex I) ≃ Fin n) (z t : I → ℂ) (central : PairIndex I → ℂ)
    {g : ℂ → ℂ} (d : SlopeDisc E.S g E.X E.Y E.ζ ⊤)
    (u : ℂ →+ Point ((datum.curve.baseChange L).baseChange ℂ))
    (aff : ∀ w, E.S w ≠ 0 → ∃ he, u w = Point.some (E.X w) (E.Y w/2) he)
    (zeroes : ∀ w, E.S w = 0 ↔ u w = 0)
    (h₁ : datum.curve.a₁ = 0) (h₂ : datum.curve.a₂ = 0) (h₃ : datum.curve.a₃ = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods E.S Λ quasi)
    (exactness : ∀ w, u w = 0 ↔ ∃ a, Λ a = w) (inj : Function.Injective Λ)
    (b : I → L) 
    (q : U) (basis : killedBy N U ≃+ TorsionCoords I N)
    (β : killedBy N H ≃+ ZMod N × ZMod N)
    (φ : H →+ Pt) (hφ : Function.Injective φ)
    (vec : ZMod N → U → (Bool → Fin 2 → H) → Idx → L)
    (tor : ZMod N → U → (Bool → Fin 2 → H) → ∀ i, Lab i → L)
    
    (base : ∀ i, algebraMap L ℂ (b i) = t i - E.ζ (z i))
    (hp : ∀ i j, u (E.q (.inl i) j) = complexPointEmbedding W L (φ (mark i j)))
    (hq : ∀ i, complexPointEmbedding W L (φ (basePt q i)) = u (z i / N))
    (row : ∀ x i, basePt (basis.symm x).val i = (β.symm (x.1 i)).val)
    (hβ : ∀ v : ℤ × ℤ, complexPointEmbedding W L
      (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (marks : ∀ i j, φ (MarkedProjection.marks mark i j) ≠ 0)
    (hs : ∀ i j, E.s i j = -2 * E.X (E.q i j) / E.Y (E.q i j))
    (D : SigmaExtension (Point (datum.curve.baseChange L)) L)
    (log : Pt → ℂ) (law : ∀ a, u (log a) = complexPointEmbedding W L a)
    (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
      sigmaMultiply E.S (log a) (log b) (log c))
    (x₀ : ∀ i j, D.Point (φ (MarkedProjection.marks mark i j))) (w : ∀ i, Lab i → ℂ)
    (hw : ∀ i j, E.q i j = N • w i j)
    (hb : ∀ i : I, ∀ j : upperMarks i, (D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness).value
        (φ (mark i j)) (x₀ (.inl i) j) (z i / N) (E.q (.inl i) j) =
          Complex.exp (centerExtend central (.inl i) j / N - t i / N * E.q (.inl i) j))
    (x : G → ∀ i j, D.Point (φ (MarkedProjection.marks mark i j)))
    {T : Type} [AddCommGroup T] (expV : (ℂ × ℂ) →+ T)
    (sectionV : Point ((datum.curve.baseChange L).baseChange ℂ) → T) (inc : ℂ →+ T)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (period : ∀ v, expV (Λ v,quasi v) = 0)
    (chart : ∀ a b, u a ≠ 0 → expV (a,b + E.ζ a) = sectionV (u a) + inc b)
    (p : U) (div : N • q = p) (nz : ∀ i, basePt p i ≠ 0)
    (lift : I → U →+ T) (pure : H → T) (htors : ∀ v, N • v = 0 → N • pure v = 0)
    (expP : ∀ i, lift i p = expV (z i,t i)) :
    let rows := hpOrbitInput q basis β f.symm
    let pts := fun y => combined (basePt (rows y).2.1) (rows y).2.2
    let ok := fun y => Good (pts y) (MarkedProjection.marks mark)
    let Q := fun y i => φ (pts y i)
    let B := fun y => vec (rows y).1 (rows y).2.1 (rows y).2.2
    (∀ y, ok y → ∀ i j, tor (rows y).1 (rows y).2.1 (rows y).2.2 i j =
      ((x y i j).value.toMul : L)) →
    (∀ y : G, ok y →
      let m := (columnSplit I N (y.toAdd ∘ f)).1.1.val
      let k := gridPeriodCount I m
      let a := gridPeriodLift f y.toAdd
      let Z := fun i => ((k i : ℂ) * Sum.elim z (fun _ => 0) i + Λ (a i)) / N
      let V := D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness
      (∀ i : I, ∀ j : upperMarks i,
        V.value (φ (mark i j)) (x y (.inl i) j) (Z (.inl i)) (E.q (.inl i) j) =
          V.value (φ (mark i j)) (x₀ (.inl i) j) (z i / N) (E.q (.inl i) j) ^ m *
            Complex.exp (-(quasi (a (.inl i)) * w (.inl i) j) +
              (((columnSplit I N (y.toAdd ∘ f)).1.2.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
                (2 * Real.pi * Complex.I / N)))) →
    let A := periodForms ((modeColumns I).trans f)
      (fullPeriods f (twistPeriods Λ quasi) (twistLiftColumns z t) central) (columnFlip ∘ f.symm)
    (∀ y : G, ok y → ∀ i,
      sectionV (complexPointEmbedding W L (Q y i)) + inc (algebraMap L ℂ (B y i)) =
      combined (fun j => lift j (rows y).2.1) (fun s j => pure ((rows y).2.2 s j)) i) →
    ∀ y, ok y → GridValues (algebraMap L ℂ)
      (gridPhysicalFamily W basePt mark φ ZMod.val N vec tor (rows y).1 (rows y).2.1 (rows y).2.2) A E
      (fun j => (gridPoint (residuePoint y.toAdd) j : ℂ)) := by
  intro rows pts ok Q B ht data A orbit y hy
  have eqR := datum.gridAffineBase φ u div z hq
  have hnz := datum.gridAffineNonzero φ u p z E.S eqR zeroes hφ nz
  obtain ⟨hd,tors,htor,hor⟩ := gridOrbitVector q basis β f lift pure htors p div
  refine gridNaturalValues W E f z t central d u aff zeroes h₁ h₂ h₃ h exactness inj (fun i => φ (basePt p i)) b
    q basis β basePt mark φ hφ vec tor eqR hnz base (datum.gridAffineMarks φ u E.q hp) marks hs D
    log law realize x₀ w hw hb x expV sectionV inc vertical period chart
    (Sum.elim (fun i => lift i q) (fun _ => 0)) tors (fun i => (hd i).trans (expP i)) htor ht
    (fun v hv => ⟨datum.gridAffinePoints φ u q basis β f Λ z hq row hβ v, data v hv⟩)
    (fun v hv i => (orbit v hv i).trans (hor v i)) y hy
#print axioms gridLiftValues
end
end Q484.Height.MarkedProjection
