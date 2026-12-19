import Q484.HeightFull.MarkedOrbitChosen
import Q484.HeightComplex.SchemeAffineProjection
import Q484.HeightFull.MarkedArchUniRealize
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] [∀ i, Fintype (Labels (upperMarks (I:=I)) i)]
local notation "K" => (upperMarks (I:=I))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
open Q484.CompareFull Q484.MovingCompare Q484.Readout Q484.Upper
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local instance orbitProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive
include he hs in
theorem markedOrbitAffine (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (W : WeierstrassCurve.Affine Ω)
    (M : WeierstrassCurve L) [M.IsElliptic] [(markedShort g₂ g₃).IsElliptic]
    (int₁ : IsIntegral ℤ M.a₁) (int₂ : IsIntegral ℤ M.a₂) (int₃ : IsIntegral ℤ M.a₃)
    (int₄ : IsIntegral ℤ M.a₄) (int₆ : IsIntegral ℤ M.a₆)
    (eq₂ : g₂ = M.c₄ / 12) (eq₃ : g₃ = M.c₆ / 216)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (heightNorm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀)
    (l : L →+* Ω) (ml : ((markedShort g₂ g₃).map l).toAffine = W)
    (extn : SigmaExtension (markedShort g₂ g₃).Point L)
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (inj₀ : Function.Injective φ₀) (sur : Function.Surjective φ₀)
    (points : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ points)
    (P : ∀ i, K i → A.points) (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (G : Over (Spec (.of L))) [GrpObj G] [IsCommMonObj G]
    (T : ∀ i, K i → Over (Spec (.of L))) [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (toBase : ∀ i j, T i j ⟶ A.variety) [∀ i j, IsMonHom (toBase i j)]
    (liftT : ∀ i j, G ⟶ T i j) [∀ i j, IsMonHom (liftT i j)]
    (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
    (Rstar : schemePoints G (fieldSource L)) (hR : ∀ i, markedGroundMap (liftV i) Rstar = R i)
    (inc : ∀ i j, schemeTorus L Unit ⟶ T i j)
    (κ₀ : ∀ i j, (markedGroundMap (toBase i j)).ker ≃+ Additive Lˣ)
    (hi₀ : ∀ i j a, ((κ₀ i j).symm a).val.toMul = unitSections L Unit (fun _ => a) ≫ inc i j)
    (s₀ : ∀ i j, A.points → schemePoints (T i j) (fieldSource L))
    (hs₀ : ∀ i j a, markedGroundMap (toBase i j) (s₀ i j a) = a)
    {S aux X Y ζ : ℂ → ℂ} (disc : SlopeDisc S aux X Y ζ ⊤)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (affine : ∀ z, S z ≠ 0 → ∃ h, proj z = Point.some (X z) (Y z/2) h)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (realize : ∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2)
    (degE : E.degree = 1)
    (surj : Function.Surjective proj)
    (family : ∀ σ : L →+* ℂ, letI : Algebra L ℂ := σ.toAlgebra
                             MarkedArchClassical E e s c g₂) :
    ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ a : ℕ, 1 ≤ a →
    ∀ᶠ n in atTop, ∀ w : ℕ, 3 ≤ w →
    let N := m n ^ a
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F] [Algebra F ℂ] [IsScalarTower L F ℂ],
    let σ := algebraMap L F
    let B := ((markedShort g₂ g₃).baseChange F).Point
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    ∃ (log' : B → ℂ) (D : SigmaExtension B F),
      (∀ a, uni (log' a) = complexPointEmbedding (markedShort g₂ g₃) F a) ∧
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (log' a) (log' b) (log' c)) ∧
    let Z := schemePoints G (Over.mk (fieldSpecMap L F))
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) (liftV i))
    let pr := fun i j => mapFieldPoints (L:=F) (toBase i j)
    let lift := fun i j => mapFieldPoints (L:=F) (liftT i j)
    ∀ (d : ℕ) [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (hx : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedY (φ₀ a)))
    (vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → Idx → F),
    let incl := restrictPoints A.variety (fieldPointArrow L F)
    let mark := fun i j => incl (P i j)
    let φ := aff
    ∀ (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (hvec : ∀ r z Y, Good (fun i => E.project _ (p z i)) mark → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E liftV (𝟙 A.variety) e s N z Y i
      ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        vec r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k / algebraMap L F c),
    ∀ (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (norm : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F prime place v) z‖)
    (cop : ¬ prime ∣ N),
    let b := fun z i => E.project _ (p z i)
    ∀ (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
      (sec : ∀ i j, A.pointsOver F → schemePoints (T i j) (Over.mk (fieldSpecMap L F)))
      (hsec : ∀ i j a, pr i j (sec i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc i j) →
      (∀ i j b, restrictPoints (T i j) (fieldPointArrow L F) (s₀ i j b) = sec i j (incl b)) →
      (∀ i k z, pr i k (lift i k z) = b z i) →
      (∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i k))) →
    let tor := hpMarkedTor pr κ sec hsec (fun i k => lift i k)
    let base : Z →+ (I → A.pointsOver F) := {
      toFun := fun z i => E.project _ (p z i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
    ∀ δ : ℝ, δ ≤ 1 →
    ∀ (limit : ℕ), Fintype.card Idx + 15 * ∑ i, Fintype.card (K i) ≤ limit →
    ∀ (period : PeriodPair) (lC : ℂ →+ A.pointsOver ℂ) (surjC : Function.Surjective lC)
    (hz : (lC 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U L 2)
    (mem : ∀ z ∉ period.lattice, (lC z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2)
    (hcoords : ∀ z (hn : z ∉ period.lattice), pivotRatios e 2 (lC z) (mem z hn) = ![X z,Y z / 2,1])
    (haff : ∀ z ∉ period.lattice, ∃ h, uni z = Point.some (X z) (Y z/2) h)
    (hzero : ∀ z ∈ period.lattice, uni z = 0)
    (hcompat : ∀ (v : A.pointsOver F) z,
      lC z = restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) v →
      complexPointEmbedding (markedShort g₂ g₃) F (aff v) = uni z),
    let datum := schemeAffineDatum e (markedShort g₂ g₃) aff period lC surjC hz mem X Y hcoords uni haff hzero hcompat inj
      (fun i => liftV i ≫ E.projection) (fun _ => inferInstance) P
    let coords := gridPhysicalFamily (markedShort g₂ g₃) datum.base datum.marks datum.affine ZMod.val N vec tor
    ∀ (power c₀ : ℕ) (heightE C₀ u boundA C timeA θ : ℝ) (w₀ : Col I (PairIndex I) → ℂ)
    (fw : complexBallApproximation F)
    (hu : ((w+w+50+130:ℕ):ℝ) ≤ u)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m n:ℝ)^(a * (labelExponent I + 2) + 1))
    (hC₀ : ((w+154+50:ℕ):ℝ) ≤ C₀) (hC : 1 ≤ C)
    (lambdaMap : ℤ × ℤ → ℂ)
    (chosen :
    ∃ β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N,
    ∃ (Q : Z) (div : N • Q = restrictPoints G (fieldPointArrow L F) Rstar),
    ∃ basis : killedBy N Z ≃+ TorsionCoords I N,
    (∀ x i, datum.base (basis.symm x).val i = (β.symm (x.1 i)).val) ∧
    (∀ v : ℤ × ℤ, complexPointEmbedding (markedShort g₂ g₃) F (aff (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = uni (lambdaMap v / (N:ℂ))) ∧
    (∃ root : ZMod N ≃+ killedBy N (Additive Fˣ),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)) ∧
      ∀ v, (basis v).1 = 0 → ∀ (i : I) (j : upperMarks i), lift i j v.val = ((κ i j).symm (root ((basis v).2 ⟨(i,j.val),j.property⟩)).val).val) ∧
    ∀ (fw : complexBallApproximation F)
    (badF : (FinitePlace F) → Finset (Fin d → ZMod N)) (badF' : (InfinitePlace F) → Finset (Fin d → ZMod N))
    (haarch : ∀ w x, (Finset.univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow idx a ∈ badF' w).card * ⌊(N:ℝ)^δ⌋₊ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (hbrecv : ∀ w ∈ receivingPlaces F place, ∀ x, (Finset.univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow idx a ∈ badF w).card * ⌊(N:ℝ)^δ⌋₊ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (loci : (FinitePlace F) → (Fin d → ZMod N) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod N × ZMod N))
    (hloc : ∀ l ∉ receivingPlaces F place, ∀ x, (∑ j, (loci l x j).card) ≤ limit)
    (ho : ∀ l ∉ receivingPlaces F place, ∀ x y, y (idx.symm .scalar) = 0 → (∀ j, y (idx.symm (.center j)) = 0) →
      x+y ∈ badF l → ∃ j, orbitShiftPair idx j (x+y) ∈ loci l x j) 
    (side : Bool)
    (A₀ cost : ℝ)
    (hu : ((w+w+50+130:ℕ):ℝ) ≤ u)
    (harch : A₀ ≤ smoothR (m n)^w) (hcost₀ : 0 ≤ cost) (hcost₁ : cost ≤ smoothR (m n)^w),
    let point := orbitProjectiveGrid Q basis β idx 1 (Q484.Height.MarkedProjection.projection datum.base datum.marks coords)
    let x := fun y => MarkedProjection.ratio (point (Multiplicative.ofAdd y))
    ∀ (hA : 0 ≤ A₀)
    (ha : ∀ v y, y ∉ badF' v → y ∉ pureSet β idx side → ∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp A₀)
    (g : FinitePlace F → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hc : ∀ s, coefficientCost s g (fun _ => 0) ≤ cost)
    (hb₃ : ∀ v y, y ∉ badF v → y ∉ pureSet β idx side → ∀ i, v (x y i) ≤ Real.exp (g v))
    (baseH recvH : ℝ) (hrecvH : 0 ≤ recvH)
    (hbase₁ : 0 ≤ baseH) (hbase₂ : baseH ≤ smoothR (m n)^w) (hrecv : recvH ≤ smoothR (m n)^w)
    (hx : ∀ y, jointEnvelope (fun z => ∃ i, x y i = z) baseH)
    {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (hs : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F prime place v) z‖)
    (hrx : ∀ v y, y ∉ badF (placeIndex F place v) → y ∉ pureSet β idx side → ∀ i, ‖embedP v (x y i)‖ ≤ Real.exp recvH)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m n:ℝ)^(a * (labelExponent I + 2) + 1)),
    ((w+154+50:ℕ):ℝ) ≤ C₀ →
    1 ≤ C →
    let act := columnProduct (columnLinear N (restrictPoints G (fieldPointArrow L F) Rstar) Q div
      (fun g : F ≃ₐ[L] F => smul_extendPoints g Rstar) basis) (pureRepresentation N β)
    ModelAt L F a d (m n) ((deg n:ℝ)^((1+θ)/2)) (a * (labelExponent I + 2) + 1) power c₀ heightE ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(limit+2):ℕ):ℝ)))
      C₀ u timeA boundA C ⊥ (fun g₁ => orbitGridUnit (N := N) idx (act g₁)) (w₀ ∘ idx)),
    ∃ β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N,
    ∃ (Q : Z) (div : N • Q = restrictPoints G (fieldPointArrow L F) Rstar),
    ∃ basis : killedBy N Z ≃+ TorsionCoords I N,
    (∀ x i, base (basis.symm x).val i = (β.symm (x.1 i)).val) ∧
    (∀ v : ℤ × ℤ, complexPointEmbedding (markedShort g₂ g₃) F (aff (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = uni (lambdaMap v / (N:ℂ))) ∧
    (∃ root : ZMod N ≃+ killedBy N (Additive Fˣ),
      algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)) ∧
      ∀ v, (basis v).1 = 0 → ∀ (i : I) (j : upperMarks i), lift i j v.val = ((κ i j).symm (root ((basis v).2 ⟨(i,j.val),j.property⟩)).val).val) ∧
    let act := columnProduct (columnLinear N (restrictPoints G (fieldPointArrow L F) Rstar) Q div
      (fun g : F ≃ₐ[L] F => smul_extendPoints g Rstar) basis) (pureRepresentation N β)
    ModelAt L F a d (m n) ((deg n:ℝ)^((1+θ)/2)) (a * (labelExponent I + 2) + 1) power c₀ heightE ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(limit+2):ℕ):ℝ)))
      C₀ u timeA boundA C ⊥ (fun g₁ => orbitGridUnit (N := N) idx (act g₁)) (w₀ ∘ idx) := by
  intro m deg hscale a ha
  filter_upwards [markedOrbitChosen E e he s hs k R c hc A₀ hmodel g₂ g₃ prime Cp
    W M int₁ int₂ int₃ int₄ int₆ eq₂ eq₃ h hh heightNorm H parallelogram h₀ diff l ml extn φ₀ inj₀ sur points ind P labels
    G T toBase liftT liftV Rstar hR inc κ₀ hi₀ s₀ hs₀ disc 
    proj affine zeros periods exactness log law realize simple ode degE family hscale a ha] with n rate
  intro w hw N F _ _ _ _ _ _ σ B move uni
  obtain ⟨lg,D,lawF,realizeF⟩ := markedArchUniRealize g₂ g₃ disc proj affine zeros periods exactness ode surj F
  refine ⟨lg,D,lawF,realizeF,?_⟩
  intro Z p pr lift d _ idx aff inj hx hy vec incl mark φ compat hvec
    place _ _ embedP norm cop b κ sec hsec hi same hp hμ tor base δ hδ limit hlimit
    period lC surjC hz mem hcoords haff hzero hcompat datum
  obtain ⟨hb,hφ,hm⟩ := schemeAffineProjection e (markedShort g₂ g₃) aff period lC surjC hz mem X Y hcoords uni haff hzero hcompat inj E liftV P
  exact rate w hw F D lg lawF realizeF d idx aff inj hx hy vec compat hvec
    place embedP norm cop κ sec hsec hi same hp hμ δ hδ limit hlimit
    datum.base datum.marks datum.affine hb hm hφ

#print axioms markedOrbitAffine
end Q484.HeightFull
