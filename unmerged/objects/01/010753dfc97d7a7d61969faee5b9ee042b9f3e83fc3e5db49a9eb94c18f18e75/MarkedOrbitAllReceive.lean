import Q484.HeightFull.MarkedOrbitVectorWindow
import Q484.HeightFull.MarkedLiftOrbitReceive
import Q484.HeightFull.MarkedReceiveWindow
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
include he hs in
theorem markedOrbitAllReceive (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp] (u t : ∀ i, Labels K i → L)
    (extn : SigmaExtension (markedShort g₂ g₃).Point L)
    (q : ∀ i, K i → (markedShort g₂ g₃).Point) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (hq : ∀ i k, q i k ≠ 0) (hr : ∀ i k, markedY (q i k) ≠ 0) (H₀ : Type) [AddCommGroup H₀] (φ₀ : H₀ →+ (markedShort g₂ g₃).Point)
    (T₀ : ∀ i, K i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ H₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Lˣ)
    (s₀ : ∀ i k, H₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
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
    ∃ H budget D₀ : ℝ, 0 ≤ H ∧ 0 < budget ∧ 0 ≤ D₀ ∧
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
    ∀ (N : ℕ)     (d : ℕ) [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
    (Z : Type) [AddCommGroup Z] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (p : Z →+ (I → E.ambientPoints F))
    (hR : ∀ i, p (N • Q) i = restrictPoints E.total (fieldPointArrow L F) (R i))
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff) (mark : ∀ i, K i → A.pointsOver F)
    (vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → Idx → F)
    (compat : ∀ z x y h, aff z = .some x y h →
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
    ∀ (φ : A.pointsOver F →+ B), Function.Injective φ →
    ∀ (T : ∀ i, K i → Type) [∀ i k, AddCommGroup (T i k)]
        (pr : ∀ i k, T i k →+ (A.pointsOver F)) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
        (sec : ∀ i k, A.pointsOver F → T i k) (hsec : ∀ i k a, pr i k (sec i k a) = a)
        (lift : ∀ i k, Z →+ T i k),
      (∀ i k z, pr i k (lift i k z) = b z i) →
      (∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i k))) →
      (∀ i k, φ (mark i k) = j (q i k)) →
      ∀ (incl : H₀ →+ (A.pointsOver F)) (inclT : ∀ i k, T₀ i k →+ T i k),
      (∀ a, φ (incl a) = j (φ₀ a)) →
      (∀ i k, inclT i k (x₀ i k) = lift i k (N • Q)) →
      (∀ i k a, incl (pr₀ i k a) = pr i k (inclT i k a)) →
      (∀ i k u, inclT i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map σ.toMonoidHom u))).val) →
      (∀ i k, inclT i k (s₀ i k (pr₀ i k (x₀ i k))) = sec i k (incl (pr₀ i k (x₀ i k)))) →
    let tor := hpMarkedTor pr κ sec hsec (fun i k => lift i k)
    ∀ (cover : ∀ a, j a ∈ Set.range φ)
      (coord : ∀ a, markedX (φ a) = markedX (aff a))
      (C₀ : ℝ) (hc₀ : 0 ≤ C₀) (hC : (prime:ℝ)^12 ≤ exp C₀)
    (hn : ∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0)
    (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
    (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))
    (fixed : ∀ v j, ‖embedP v (algebraMap L F (curveCoefficient (fun _ => g₂) (fun _ => g₃) u t j))‖ ≤ exp C₀)
        (away : FinitePlace F → Finset (Fin d → ZMod N))
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖embedP v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖embedP v M.a₂‖ ≤ 1)
    (disk : ∀ v, AddSubgroup (M.map (embedP v)).toAffine.Point)
    (mem : ∀ v P, P ∈ disk v ↔ P = 0 ∨
      ∃ (x y : Cp) (h : (M.map (embedP v)).toAffine.Nonsingular x y), P = .some x y h ∧ (prime:ℝ)^12 ≤ ‖x‖),
    let base : Z →+ (I → A.pointsOver F) := {
      toFun := fun z i => E.project _ (p z i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
    ∃ aux : ∀ i, K i → Fin 3 → A.pointsOver F,
    let atp := fun v => hpWindowBallBad idx Q basis β base (AddMonoidHom.id (A.pointsOver F)) (hpSlopeWindow mark aux)
      ((disk v).comap ((jetPointMap M (embedP v)).comp
        ((gridModelEquiv M.toAffine ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6).symm.toAddMonoidHom.comp aff)))
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    ∀ v y, y ∉ markedSplice place away atp (placeIndex F place v) →
    ∀ l, ‖embedP v (ratio (orbitProjectiveGrid Q basis β idx 1
      (Q484.Height.MarkedProjection.projection base mark coords) (Multiplicative.ofAdd y)) l)‖ ≤
        exp (max (4*C₀) (max budget (H+66*D₀+84*Real.log prime))) := by
  obtain ⟨H,hH,B,hB,rowBound⟩ := markedOrbitVectorWindow E e he s hs k R c hc A₀ hmodel g₂ g₃ prime Cp u t
  obtain ⟨win,D₀,nn,works⟩ := markedLiftOrbitReceive extn q originPt hA hq hr H₀ φ₀ T₀ pr₀ κ₀ s₀ hs₀ x₀ disc emb proj periods exactness log law realize simple ode Cp
  refine ⟨H,B,D₀,hH,hB,nn,?_⟩
  intro F _ _ _ _ σ j B' D emb' log' comp comm law' realize' nz hp hy N d _ idx Z _ Q basis β p hR aff inj mark vec compat hvec place _ _ embedP norm cop b φ hinj T instT pr κ sec hsec lift hl hμ heq incl inclT ec tx tp tk ts tor cover coord C₀ hc₀ hC hn hu ht fixed away M _ _ h1 h2 h3 h4 h6 a1 a2 disk mem base
  letI := instT
  obtain ⟨aux,_,transfer⟩ := markedReceiveWindow (M:=Cp) j φ cover aff coord q mark heq win
  refine ⟨aux,?_⟩
  apply rowBound F N d idx Z Q basis β p hR aff inj mark vec compat hvec place embedP norm cop tor C₀ D₀ hc₀ hC hn hu ht fixed away aux M h1 h2 h3 h4 h6 a1 a2 disk mem
  intro v y row P good hx window
  have hg : Good (combined (base row.2.1) row.2.2) (marks mark) := by
    intro i
    refine ⟨fun eq => (good i).1 (by unfold P; rw [eq,map_zero]),fun k => ⟨?_,?_⟩⟩
    · exact fun eq => ((good i).2 k).1 (congrArg aff eq)
    · intro eq
      apply ((good i).2 k).2
      unfold P
      rw [eq,map_neg]
  apply works F D emb' log' comp comm law' realize' nz hp hy (embedP v) prime
    (by exact_mod_cast (Fact.out : Nat.Prime prime).one_lt.le) Z (A.pointsOver F) φ hinj mark T pr κ sec hsec lift b hl hμ heq (N • Q) Q N d basis β idx.symm rfl incl inclT ec tx tp tk ts (Multiplicative.ofAdd y) hg
  apply transfer (embedP v) prime (base row.2.1)
  intro i k w hw _
  rw [map_add]
  exact (window i k (aff w) (by
    have hw' : aff w ∈ aff '' (↑(slopeWindow (mark i k) (aux i k)) : Set (A.pointsOver F)) := ⟨w,hw,rfl⟩
    rw [image_slopeWindow] at hw'; exact hw')).2
#print axioms markedOrbitAllReceive
end Q484.HeightFull

