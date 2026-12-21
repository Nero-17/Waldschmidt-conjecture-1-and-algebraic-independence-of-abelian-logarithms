import Q484.HeightFull.MarkedOrbitGroundScale
import Q484.HeightFull.MarkedOrbitReceiveScale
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
include he hs in
theorem markedOrbitReceiveGround (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (extn : SigmaExtension (markedShort g₂ g₃).Point L)
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (inj₀ : Function.Injective φ₀) (sur : Function.Surjective φ₀)
    (P : ∀ i, K i → A.points) (hn : ∀ i j, (2 : ℕ) • P i j ≠ 0)
    (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (hr : ∀ i j, markedY (φ₀ (P i j)) ≠ 0)
    (T₀ : ∀ i, K i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ A.points) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Lˣ)
    (s₀ : ∀ i k, A.points → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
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
    ∀     (d : ℕ) [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
    (Z : Type) [AddCommGroup Z] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (p : Z →+ (I → E.ambientPoints F))
    (hR : ∀ i, p (N • Q) i = restrictPoints E.total (fieldPointArrow L F) (R i))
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
    (hvec : ∀ x : Multiplicative (Fin d → ZMod N),
      let input := hpOrbitInput Q basis β idx x
      let Y := combined (p input.2.1) (orbitPurePoint (markedVectorBasis E e F β) (x.toAdd ∘ idx.symm))
      let b := fun z i => E.project _ (p z i)
      Good (combined (b input.2.1) input.2.2) (marks mark) →
      ∀ i, ∀ hy : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      vec input.1 input.2.1 input.2.2 i = vectorAt E (Y i) (sectionValueAt E e s 2 (E.project _ (Y i)) hy) k / algebraMap L F c),
    ∀ (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (norm : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F prime place v) z‖)
    (cop : ¬ prime ∣ N),
    let b := fun z i => E.project _ (p z i)
    ∀ (T : ∀ i, K i → Type) [∀ i k, AddCommGroup (T i k)]
        (pr : ∀ i k, T i k →+ (A.pointsOver F)) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
        (sec : ∀ i k, A.pointsOver F → T i k) (hsec : ∀ i k a, pr i k (sec i k a) = a)
        (lift : ∀ i k, Z →+ T i k),
      (∀ i k z, pr i k (lift i k z) = b z i) →
      (∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i k))) →
      ∀ (inclT : ∀ i k, T₀ i k →+ T i k),
      (∀ i k, inclT i k (x₀ i k) = lift i k (N • Q)) →
      (∀ i k a, incl (pr₀ i k a) = pr i k (inclT i k a)) →
      (∀ i k u, inclT i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map σ.toMonoidHom u))).val) →
      (∀ i k, inclT i k (s₀ i k (pr₀ i k (x₀ i k))) = sec i k (incl (pr₀ i k (x₀ i k)))) →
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
    ∀ v y, y ∉ bad (placeIndex F place v) →
    ∀ l, ‖embedP v (ratio (orbitProjectiveGrid Q basis β idx 1
      (Q484.Height.MarkedProjection.projection base mark coords) (Multiplicative.ofAdd y)) l)‖ ≤
        exp recvH := by
  intro m deg hscale a
  let q := fun i j => φ₀ (P i j)
  have hq : ∀ i j, q i j ≠ 0 := by
    intro i j eq
    have hzero : P i j = 0 := inj₀ (eq.trans (map_zero φ₀).symm)
    exact hn i j (by rw [hzero,smul_zero])
  let u := fun i j => markedX (φ₀ (marks P i j))
  let t := fun i j => markedY (φ₀ (marks P i j))
  filter_upwards [markedOrbitReceiveScale E e he s hs k R c hc A₀ hmodel g₂ g₃ prime Cp u t
    extn q originPt hA hq hr A.points φ₀ T₀ pr₀ κ₀ s₀ hs₀ x₀
    disc emb proj periods exactness log law realize simple ode hscale a] with n rate
  intro w hw N
  obtain ⟨recvH,hrecv,hscl,row⟩ := rate w hw
  refine ⟨recvH,hrecv,hscl,?_⟩
  intro F _ _ _ _ σ j B D emb' log' comp comm law' realize' nz hp hy' d _ idx
    Z _ Q basis β p hR aff inj hx hy vec incl mark φ compat hvec place _ _ embedP norm cop b T instT
    pr κ sec hsec lift hl hμ inclT tx tp tk ts
  letI := instT
  have hi : Function.Injective φ := (markedTransport (vectorGridShort (L:=F) g₂ g₃)).injective.comp inj
  have ec : ∀ a, φ (incl a) = j (φ₀ a) := by
    apply markedOrbitMapNatural φ₀ φ inj₀ hi
    · intro a
      exact (markedTransport_x _ _).trans (hx a)
    · intro a
      exact (markedTransport_y _ _).trans (hy a)
  refine row F D emb' log' comp comm law' realize' nz hp hy' d idx Z Q basis β p hR aff inj
    mark vec compat hvec place embedP norm cop φ hi T pr κ sec hsec lift hl hμ
    (fun i j => ec (P i j)) incl inclT ec tx tp tk ts ?_ (fun a => markedTransport_x _ (aff a)) ?_ ?_ ?_
  · intro a
    obtain ⟨x,rfl⟩ := sur a
    exact ⟨incl x,ec x⟩
  · rintro (i|i) j hbad
    · apply hn i j
      apply fieldPoints_injective L F A.variety
      rw [map_nsmul,map_zero]
      apply inj
      rw [map_nsmul,map_zero]
      exact hbad
    · exact Empty.elim j
  · rintro (i|i) j
    · exact hx (P i j)
    · exact Empty.elim j
  · rintro (i|i) j
    · exact hy (P i j)
    · exact Empty.elim j
#print axioms markedOrbitReceiveGround
end Q484.HeightFull

