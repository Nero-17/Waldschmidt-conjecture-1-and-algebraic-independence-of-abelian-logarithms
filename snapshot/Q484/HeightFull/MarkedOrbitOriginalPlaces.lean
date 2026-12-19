import Q484.HeightFull.MarkedOrbitOriginalFinite
import Q484.HeightFull.MarkedArchBasis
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
variable [Algebra L ℂ] {C : Type} [AddCommGroup C]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
include he hs in
theorem markedOrbitOriginalPlaces (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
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
    (emb : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = emb a)
    (realize : ∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2)
    (degE : E.degree = 1)
    (family : ∀ σ : L →+* ℂ, letI : Algebra L ℂ := σ.toAlgebra
                             MarkedArchClassical E e s c g₂) :
    ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ a : ℕ, 1 ≤ a →
    ∀ᶠ n in atTop, ∀ w : ℕ, 3 ≤ w →
    let N := m n ^ a
    ∃ recvH : ℝ, 0 ≤ recvH ∧ recvH ≤ smoothR (m n)^w ∧
    ∃ archH : ℝ, 0 ≤ archH ∧ archH ≤ smoothR (m n)^w ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ],
      let σ := algebraMap L F
      let j := markedMapPoint σ g₂ g₃
      let B := ((markedShort g₂ g₃).baseChange F).Point
      let eqv := markedTransport (vectorGridShort (L:=F) g₂ g₃)
      ∀ (D : SigmaExtension B F) (emb' : B →+ C) (log' : B → ℂ),
      (∀ z, algebraMap F ℂ (σ z) = algebraMap L ℂ z) →
      (∀ a, emb' (eqv.symm (j a)) = emb a) → (∀ a, proj (log' a) = emb' a) →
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
    (∀ x i, base (basis.symm x).val i = (β.symm (x.1 i)).val) →
    ∀ δ : ℝ, δ ≤ 1 →
    ∀ (limit : ℕ), Fintype.card Idx + 15 * ∑ i, Fintype.card (K i) ≤ limit →
    ∀ (pure : Finset (Fin d → ZMod N)),
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    let pts := orbitProjectiveGrid Q basis β idx 1 (Q484.Height.MarkedProjection.projection base mark coords)
    let x := fun y => ratio (pts (Multiplicative.ofAdd y))
    (∃ bad : InfinitePlace F → Finset (Fin d → ZMod N),
      (∀ v y, (Finset.univ.filter fun l : Idx → ZMod N × ZMod N =>
        y + orbitShiftRow idx l ∈ bad v).card * ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (Idx → ZMod N × ZMod N)) ∧
      ∀ v y, y ∉ bad v → ∀ i, ‖v.embedding (x y i)‖ ≤ exp archH) ∧
    (∃ baseH : ℝ, 0 ≤ baseH ∧ baseH ≤ smoothR (m n)^w ∧
      ∀ y, jointEnvelope (fun z => ∃ l, x y l = z) baseH) ∧
    ∃ (bad : FinitePlace F → Finset (Fin d → ZMod N))
      (loci : FinitePlace F → (Fin d → ZMod N) → Idx → Finset (ZMod N × ZMod N)),
    (∀ w ∈ receivingPlaces F place, ∀ y, (Finset.univ.filter fun a : Idx → ZMod N × ZMod N =>
      y + orbitShiftRow idx a ∈ bad w).card * ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (Idx → ZMod N × ZMod N)) ∧
    (∀ l ∉ receivingPlaces F place, ∀ y, (∑ j, (loci l y j).card) ≤ limit) ∧
    (∀ l ∉ receivingPlaces F place, ∀ y z, z (idx.symm .scalar) = 0 → (∀ j, z (idx.symm (.center j)) = 0) →
      y+z ∈ bad l → ∃ j, orbitShiftPair idx j (y+z) ∈ loci l y j) ∧
    (∀ v y, y ∉ bad (placeIndex F place v) → y ∉ pure → ∀ i, ‖embedP v (x y i)‖ ≤ exp recvH) ∧
    ∃ (cost : ℝ) (g : FinitePlace F → ℝ), 0 ≤ cost ∧ cost ≤ smoothR (m n)^w ∧
      (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s g (fun _ => 0) ≤ cost) ∧
      ∀ v y, y ∉ bad v → y ∉ pure → ∀ i, v (x y i) ≤ exp (g v) := by
  intro m deg hscale a ha
  obtain ⟨hn,⟨originPt,hA⟩,hr⟩ := markedOriginalInputs points ind φ₀ P labels
  filter_upwards [markedOrbitOriginalFinite E e he s hs k R c hc A₀ hmodel g₂ g₃ prime Cp
    W M int₁ int₂ int₃ int₄ int₆ eq₂ eq₃ h hh heightNorm H parallelogram h₀ diff l ml extn φ₀ inj₀ sur points ind P labels
    G T toBase liftT liftV Rstar hR inc κ₀ hi₀ s₀ hs₀ disc emb proj periods exactness log law realize simple ode hscale a ha,
    markedArchBasis E e s hs k R degE c hc g₂ g₃ φ₀ P hn G T toBase liftT liftV Rstar hR
      inc κ₀ hi₀ s₀ hs₀ disc proj periods exactness ode family hscale a,
    hscale.m_top.eventually (eventually_ge_atTop
      (Fintype.card (Option (Bool × (Σ j, Labels K j)))*Fintype.card Idx))] with n rate arch hn'
  intro w hw N
  have hN : Fintype.card (Option (Bool × (Σ j, Labels K j)))*Fintype.card Idx ≤ N :=
    hn'.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨recvH,hrecv,hscl,row⟩ := rate w hw
  obtain ⟨archH,harch,harch',archRow⟩ := arch w (by omega)
  refine ⟨recvH,hrecv,hscl,archH,harch,harch',?_⟩
  intro F _ _ _ _ σ j B eqv D emb' log' comp comm law' realize' nz hp hy' Z p pr lift
    d _ idx Q basis β div aff inj hx hy vec incl mark φ compat hvec place _ _ embedP norm cop b κ sec hsec hi same hl hμ
    tor base hbase δ hδ limit hlim pure coords pts x
  refine ⟨?_,row F D emb' log' comp comm law' realize' nz hp hy' d idx Q basis β
    div aff inj hx hy vec compat hvec place embedP norm cop κ sec hsec hi same hl hμ
    hbase δ hδ limit hlim pure⟩
  exact archRow F D emb' log' comp law' realize' nz hp hy' d idx Q basis β
    div aff inj hx hy vec compat hvec κ sec hsec hi same hl hμ hbase δ hδ hN

#print axioms markedOrbitOriginalPlaces
end Q484.HeightFull
