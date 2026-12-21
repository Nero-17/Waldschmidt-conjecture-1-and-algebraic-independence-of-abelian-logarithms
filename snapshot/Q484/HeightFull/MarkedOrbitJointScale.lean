import Q484.HeightFull.MarkedOrbitChartScale
import Q484.HeightFull.MarkedOrbitReceiveScheme
import Q484.HeightFull.MarkedChartVector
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
variable {K : I → Type} [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
variable [∀ i, Fintype (K i)]
open Q484.HeightGrid
variable [Algebra L ℂ] {C : Type} [AddCommGroup C]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
include he hs in
theorem markedOrbitJointScale (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (W : WeierstrassCurve.Affine Ω)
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
    (P : ∀ i, K i → A.points) (hn : ∀ i j, (2 : ℕ) • P i j ≠ 0)
    (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (hr : ∀ i j, markedY (φ₀ (P i j)) ≠ 0)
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
    (emb : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = emb a)
    (realize : ∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2) :
    ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ a : ℕ,
    ∀ᶠ n in atTop, ∀ w : ℕ, 2 ≤ w →
    let N := m n ^ a
    ∃ recvH : ℝ, 0 ≤ recvH ∧ recvH ≤ smoothR (m n)^w ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ],
      let σ := algebraMap L F
      let j := markedMapPoint σ g₂ g₃
      let B := (markedShort (σ g₂) (σ g₃)).Point
      ∀ (D : SigmaExtension B F) (emb' : B →+ C) (log' : B → ℂ),
      (∀ z, algebraMap F ℂ (σ z) = algebraMap L ℂ z) →
      (∀ a, emb' (j a) = emb a) → (∀ a, proj (log' a) = emb' a) →
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (log' a) (log' b) (log' c)) →
      (∀ a z, proj z = emb' a → a ≠ 0 → S z ≠ 0) →
      (∀ a z, proj z = emb' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, proj z = emb' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
    let Z := schemePoints G (Over.mk (fieldSpecMap L F))
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) (liftV i))
    let pr := fun i j => mapFieldPoints (L:=F) (toBase i j)
    let lift := fun i j => mapFieldPoints (L:=F) (liftT i j)
    ∀ (d : ℕ) [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
    (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (div : N • Q = restrictPoints G (fieldPointArrow L F) Rstar)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (hx : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedY (φ₀ a)))
    (vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → Idx → F),
    let incl := restrictPoints A.variety (fieldPointArrow L F)
    let mark := fun i j => incl (P i j)
    let φ := (markedTransport (vectorGridShort (L:=F) g₂ g₃)).toAddMonoidHom.comp aff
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
    ∀ (away : FinitePlace F → Finset (Fin d → ZMod N))
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖embedP v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖embedP v M.a₂‖ ≤ 1)
    (a3 : ∀ v, ‖embedP v M.a₃‖ ≤ 1) (a4 : ∀ v, ‖embedP v M.a₄‖ ≤ 1)
    (a6 : ∀ v, ‖embedP v M.a₆‖ ≤ 1),
    let base : Z →+ (I → A.pointsOver F) := {
      toFun := fun z i => E.project _ (p z i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
    (∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N base z)) →
    ∀ δ : ℝ, δ ≤ 1 → Fintype.card Idx + 15 * ∑ i, Fintype.card (K i) ≤ N →
    ∃ bad : FinitePlace F → Finset (Fin d → ZMod N),
    (∀ w ∉ receivingPlaces F place, bad w = away w) ∧
    (∀ w ∈ receivingPlaces F place, ∀ x, (Finset.univ.filter fun a : Idx → ZMod N × ZMod N =>
      x + orbitShiftRow idx a ∈ bad w).card * ⌊(N:ℝ)^δ⌋₊ ≤
        Fintype.card (Idx → ZMod N × ZMod N)) ∧
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    (∃ baseH : ℝ, 0 ≤ baseH ∧ baseH ≤ smoothR (m n)^w ∧
      ∀ y : Fin d → ZMod N, jointEnvelope (fun z => ∃ l, ratio (orbitProjectiveGrid Q basis β idx 1
        (Q484.Height.MarkedProjection.projection base mark coords) (Multiplicative.ofAdd y)) l = z) baseH) ∧
    ∀ v y, y ∉ bad (placeIndex F place v) →
    ∀ l, ‖embedP v (ratio (orbitProjectiveGrid Q basis β idx 1
      (Q484.Height.MarkedProjection.projection base mark coords) (Multiplicative.ofAdd y)) l)‖ ≤
        exp recvH := by
  intro m deg hscale a
  filter_upwards [markedOrbitReceiveScheme E e he s hs k R c hc A₀ hmodel g₂ g₃ prime Cp
    extn φ₀ inj₀ sur P hn originPt hA hr G T toBase liftT liftV Rstar hR
    inc κ₀ hi₀ s₀ hs₀ disc emb proj periods exactness log law realize simple ode hscale a,
    markedOrbitChartScale E e he s hs k R c A₀ hmodel g₂ g₃ W h hh heightNorm H
    parallelogram h₀ diff l ml extn φ₀ inj₀ P hn originPt hA hr G T toBase liftT liftV Rstar hR
    inc κ₀ hi₀ s₀ hs₀ disc emb proj periods exactness log law realize simple ode hscale a] with n rate height
  intro w hw N
  obtain ⟨recvH,hrecv,hscl,row⟩ := rate w hw
  refine ⟨recvH,hrecv,hscl,?_⟩
  intro F _ _ _ _ σ j B D emb' log' comp comm law' realize' nz hp hy' Z p pr lift
    d _ idx Q basis β div aff inj hx hy vec incl mark φ compat hvec place _ _ embedP norm cop b κ sec hsec hi same hl hμ
    tor away M _ _ h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 base hbase δ hδ hN
  obtain ⟨bad,un,card,recv⟩ := row F D emb' log' comp comm law' realize' nz hp hy' d idx Q basis β
    div aff inj hx hy vec compat (markedChartVector E e s liftV k c mark idx Q basis β vec hvec)
    place embedP norm cop κ sec hsec hi same hl hμ away M h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 hbase δ hδ hN
  refine ⟨bad,un,card,?_,recv⟩
  exact height w hw F D emb' log' comp comm law' realize' nz hp hy' d idx Q basis β div aff inj hx hy
    vec compat hvec κ sec hsec hi same hl hμ

#print axioms markedOrbitJointScale
end Q484.HeightFull
