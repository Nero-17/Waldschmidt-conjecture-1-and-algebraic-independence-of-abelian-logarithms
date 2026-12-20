import Q484.HeightFull.GridUniformFactor
import Q484.HeightComplex.SchemeAffineModel
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height.MarkedProjection
open Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods Q484.Crystal Q484.Mixed ComplexFactor Q484.FourierCut
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [CharZero L]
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

theorem gridOpenValues (E : EllipticChart Lab)
    (f : Col I (PairIndex I) ≃ Fin n) (z t : I → ℂ) (central : PairIndex I → ℂ)
    {g : ℂ → ℂ} (d : SlopeDisc E.S g E.X E.Y E.ζ ⊤)
    (σ : L →ₐ[ℚ] ℂ) :
    letI : Algebra L ℂ := σ.toRingHom.toAlgebra
    ∀ (u : ℂ →+ Point ((datum.curve.baseChange L).baseChange ℂ))
    (aff : ∀ w, E.S w ≠ 0 → ∃ he, u w = Point.some (E.X w) (E.Y w/2) he)
    (zeroes : ∀ w, E.S w = 0 ↔ u w = 0)
    (h₁ : datum.curve.a₁ = 0) (h₂ : datum.curve.a₂ = 0) (h₃ : datum.curve.a₃ = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods E.S Λ quasi)
    (exactness : ∀ w, u w = 0 ↔ ∃ a, Λ a = w) (inj : Function.Injective Λ)
    (b : I → L) 
    (q : U) (basis : killedBy N U ≃+ TorsionCoords I N)
    (β : killedBy N H ≃+ ZMod N × ZMod N)
    (φ : H →+ Pt) (hφ : Function.Injective φ) (outside : (0 : H).toMul.left (⊥ : PrimeSpectrum L) ∉ datum.affineOpen)
    (openChart : ∀ v : H, ∀ x y h, φ v = Point.some x y h →
      ∃ hv : v.toMul.left (⊥ : PrimeSpectrum L) ∈ datum.affineOpen,
        Q484.Geometry.sectionValue datum.affineOpen datum.affineX v.toMul.left hv = x ∧
        Q484.Geometry.sectionValue datum.affineOpen datum.affineY v.toMul.left hv = y)
    {C : Type*} [AddCommGroup C] (uniformMap : ℂ →+ C) (per : ∀ a, uniformMap (Λ a) = 0)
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
    (surj : Function.Surjective u),
    ∃ (D : SigmaExtension (Point (datum.curve.baseChange L)) L)
    (log : Pt → ℂ) (law : ∀ a, u (log a) = complexPointEmbedding W L a)
    (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
      sigmaMultiply E.S (log a) (log b) (log c)),
    ∀ (liftT : ∀ i j, U →+ D.Point (φ (MarkedProjection.marks mark i j)))
    (projT : ∀ (i : I) (j : upperMarks i) v, D.model.π (φ (mark i j)) (liftT (.inl i) j v) = φ (basePt v i))
     (w : ∀ i, Lab i → ℂ)
    (hw : ∀ i j, E.q i j = N • w i j)
    (hb : ∀ i : I, ∀ j : upperMarks i, (D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness).value
        (φ (mark i j)) (liftT (.inl i) j q) (z i / N) (E.q (.inl i) j) =
          Complex.exp (centerExtend central (.inl i) j / N - t i / N * E.q (.inl i) j))
    (center : ∀ (i : I) (j : upperMarks i) (r : TorsionCoords I N) (v : ℤ × ℤ),
      ((v.1 : ZMod N),(v.2 : ZMod N)) = r.1 i →
      (D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness).value
        (φ (mark i j)) (liftT (.inl i) j (basis.symm r).val) (Λ v / N) (E.q (.inl i) j) =
        Complex.exp (-(quasi v * w (.inl i) j) + ((r.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N)))
    {T : Type} [AddCommGroup T] (expV : (ℂ × ℂ) →+ T)
    (sectionV : Point ((datum.curve.baseChange L).baseChange ℂ) → T) (inc : ℂ →+ T)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (period : ∀ v, expV (Λ v,quasi v) = 0)
    (chart : ∀ a b, u a ≠ 0 → expV (a,b + E.ζ a) = sectionV (u a) + inc b)
    (p : U) (div : N • q = p) (nz : ∀ i, basePt p i ≠ 0)
    (lift : I → U →+ T) (pure : H → T) (htors : ∀ v, N • v = 0 → N • pure v = 0)
    (sectionP : ∀ i, lift i p = sectionV (complexPointEmbedding W L (φ (basePt p i))) +
      inc (algebraMap L ℂ (b i))),
    let rows := hpOrbitInput q basis β f.symm
    let pts := fun y => combined (basePt (rows y).2.1) (rows y).2.2
    let ok := fun y => Good (pts y) (MarkedProjection.marks mark)
    let Q := fun y i => φ (pts y i)
    let B := fun y => vec (rows y).1 (rows y).2.1 (rows y).2.2
    (∀ y, ok y → ∀ i j, tor (rows y).1 (rows y).2.1 (rows y).2.2 i j =
      ((liftT i j (rows y).2.1).value.toMul : L)) →
    let A := periodForms ((modeColumns I).trans f)
      (fullPeriods f (twistPeriods Λ quasi) (twistLiftColumns z t) central) (columnFlip ∘ f.symm)
    (∀ y : G, ok y → ∀ i,
      sectionV (complexPointEmbedding W L (Q y i)) + inc (algebraMap L ℂ (B y i)) =
      combined (fun j => lift j (rows y).2.1) (fun s j => pure ((rows y).2.2 s j)) i) →
    ∃ emb : H →+ C,
    (∀ i j, uniformMap (E.q i j) = emb (MarkedProjection.marks mark i j)) ∧
    (∀ y i, uniformMap (A.z i (hpComplexCenter y)) = emb (pts y i)) ∧
    ∀ y, ok y → GridValues σ.toRingHom
      (gridPhysicalFamily W basePt mark datum.affine ZMod.val N vec tor (rows y).1 (rows y).2.1 (rows y).2.2) A E
      (fun j => (gridPoint (residuePoint y.toAdd) j : ℂ)) := by
  intro u aff zeroes h₁ h₂ h₃ Λ quasi h exactness inj b q basis β φ hφ outside openChart C _ uniformMap per vec tor
    base hp hq row hβ marks hs surj
  letI : Algebra L ℂ := σ.toRingHom.toAlgebra
  choose log law using fun a => surj (complexPointEmbedding W L a)
  obtain ⟨D,realize,_⟩ := sigma_weierstrass W h₁ h₂ h₃ h d u aff exactness zeroes log law
  refine ⟨D,log,law,realize,?_⟩
  intro liftT projT w hw hb center T _ expV sectionV inc vertical period chart p div nz lift pure
    htors sectionP rows pts ok Q B ht A orbit
  obtain ⟨j,hj⟩ := gridUniformFactor u uniformMap surj (by
    intro v hv
    obtain ⟨a,rfl⟩ := (exactness v).mp hv
    exact per a)
  obtain ⟨hm,hp₀,vals⟩ := gridSchemeValues datum E f z t central d u aff zeroes h₁ h₂ h₃ h
    exactness inj b q basis β φ hφ (datum.affineModel φ outside openChart hφ) vec tor base hp hq
    row hβ marks hs D log law realize liftT projT w hw hb center expV sectionV inc vertical period
    chart p div nz lift pure htors sectionP ht orbit
  exact ⟨j.comp ((complexPointEmbedding W L).comp φ),
    fun i l => (hj _).symm.trans (congrArg j (hm i l)),
    fun y i => (hj _).symm.trans (congrArg j (hp₀ y i)), vals⟩
#print axioms gridOpenValues
end
end Q484.Height.MarkedProjection

