import Q484.HeightFull.MarkedArchModel
import Q484.HeightFull.MarkedArchVecBasis
import Q484.HeightFull.MarkedArchTorPull
import Q484.HeightFull.MarkedArchRefBase
import Q484.HeightFull.MarkedArchGround
import Q484.HeightFull.MarkedArchCurveBasis
import Q484.HeightFull.MarkedArchSigmaSource
import Q484.HeightFull.MarkedArchSigmaTarget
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
include hs in
theorem markedArchBasis (degE : E.degree = 1) (c : L) (hc : c ≠ 0) (g₂ g₃ : L)
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point)
    (P : ∀ i, K i → A.points) (hn : ∀ i j, (2 : ℕ) • P i j ≠ 0)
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
    (proj : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2)
    (family : ∀ σ : L →+* ℂ, letI : Algebra L ℂ := σ.toAlgebra
                             MarkedArchClassical E e s c g₂) :
    ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ a : ℕ,
    ∀ᶠ n in atTop, ∀ w : ℕ, 2 ≤ w →
    let N := m n ^ a
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ A₀ ≤ smoothR (m n)^w ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ],
      let σ := algebraMap L F
      let B := ((markedShort g₂ g₃).baseChange F).Point
      ∀ (D : SigmaExtension B F) (emb' : B →+ C) (log' : B → ℂ),
      (∀ z, algebraMap F ℂ (σ z) = algebraMap L ℂ z) →
      (∀ a, proj (log' a) = emb' a) →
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
    Fintype.card (Option (Bool × (Σ j, Labels K j)))*Fintype.card Idx ≤ N →
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    let pts := orbitProjectiveGrid Q basis β idx 1 (Q484.Height.MarkedProjection.projection base mark coords)
    let x := fun y => ratio (pts (Multiplicative.ofAdd y))
    ∃ bad : InfinitePlace F → Finset (Fin d → ZMod N),
      (∀ v y, (Finset.univ.filter fun l : Idx → ZMod N × ZMod N =>
        y + orbitShiftRow idx l ∈ bad v).card * ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (Idx → ZMod N × ZMod N)) ∧
      ∀ v y, y ∉ bad v → ∀ i, ‖v.embedding (x y i)‖ ≤ exp A₀ := by
  let u := fun i j => markedX (φ₀ (marks P i j))
  let t := fun i j => markedY (φ₀ (marks P i j))
  let param := fun i j => -2 * u i j / t i j
  let ground : ∀ i, Labels K i → L := fun i => match i with
    | .inl i => fun j => (markedCoordinate (markedGroundMap (toBase i j)) (κ₀ i j)
        (s₀ i j) (hs₀ i j) (markedGroundMap (liftT i j) Rstar) : L)
    | .inr _ => fun j => Empty.elim j
  let models := fun σ : L →+* ℂ =>
    letI : Algebra L ℂ := σ.toAlgebra
    markedArchModel E e s R c g₂ (family σ) P hn ground param
  intro m deg hscale a
  filter_upwards [markedArchOrbitScale g₂ g₃ u t models hscale a] with n rate
  intro w hw N
  obtain ⟨A₀,hA,hsize,row⟩ := rate w hw
  refine ⟨A₀,hA,hsize,?_⟩
  intro F _ _ _ _ σ B D emb' log' comp law' realize' nz hp hy' Z p pr lift d _ idx Q basis β div
    aff inj hx hy vec incl mark φ compat hvec b κ sec hsec hi same hl hμ tor base hbase δ hδ hN coords pts x
  obtain ⟨hn',hu,ht,hparam⟩ := markedArchCurveBasis (A:=A) g₂ g₃ φ₀ P hn aff inj hx hy
  let DF := markedPullSigma D aff
  obtain ⟨f,hf,hval,hY⟩ := markedArchTorPull (markedShort g₂ g₃) DF aff base mark pr lift κ sec hsec hl hμ N vec
  let a₀ := fun i j => gridParameter (markedShort g₂ g₃) (aff (marks mark i j))
  let source := markedArchSigmaSource g₂ disc proj periods exactness ode aff inj emb' log' comp law' nz hp hy'
  have chart (z : A.pointsOver F) (hz : z ≠ 0) :
      z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 := by
    cases he : aff z with
    | zero => exact (hz (inj (he.trans (map_zero aff).symm))).elim
    | some x y h => exact (compat z x y h he).choose
  refine row F idx Q basis β base mark aff vec tor hn' hu ht inj hbase hδ hN DF (marks mark) f a₀ ?_
  intro τ σ₀ model
  letI : Algebra L ℂ := σ₀.toAlgebra
  let τ₀ : F →ₐ[L] ℂ := { τ with commutes' := fun _ => rfl }
  let data := family σ₀
  let inclC := restrictPoints A.variety (changeArrow τ₀)
  obtain ⟨lg,law,⟨target⟩⟩ := markedArchSigmaTarget E e s c g₂ g₃ data aff inj compat τ₀
  have marksC (i) (j : Labels K i) : inclC (marks mark i j) = model.projC (model.w i j) := by
    cases i with
    | inr i => exact Empty.elim j
    | inl i => exact (markedArchIncl A.variety τ₀ (P i j)).trans (data.onto _).choose_spec.symm
  refine ⟨inclC,inclC,lg,markedArchInclInj A τ₀,?_,law,?_,marksC,?_,?_,?_,?_,marksC,?_⟩
  · intro z v hnz he hs'
    have hh := (markedArchAffineXY e g₂ g₃ aff inj compat τ₀ data.projC data.X data.Y data.chart z v he hnz).1
    exact hh.trans ((eq_div_iff (pow_ne_zero 2 hs')).mpr (data.disc.coord v trivial hs').symm)
  · exact markedArchSigmaTransfer DF source target (fun a b c => realize' (aff a) (aff b) (aff c))
  · intro i j
    cases i with
    | inr i => exact Empty.elim j
    | inl i =>
      rw [hf]
      exact (markedArchRefBaseChange E liftV Rstar hR Q div τ₀ i).trans (data.onto _).choose_spec.symm
  · intro i j
    cases i with
    | inr i => exact Empty.elim j
    | inl i =>
      exact congrArg τ ((hval 0 (N • Q) 0 (.inl i) j).symm.trans
        (markedArchGround (A:=A) G T toBase liftT Rstar inc κ₀ hi₀ s₀ hs₀ F N Q div κ sec hsec hi same 0 0 i j))
  · exact fun i j => congrArg τ (hparam i j)
  · exact fun i j v => congrArg inclC (hf i j v)
  · intro y r pts₀ good
    refine ⟨hY r.1 r.2.1 r.2.2,?_⟩
    intro i
    let z := fun i => (data.lift (restrictPoints E.total (fieldPointArrow L ℂ) (R i))).choose
    exact markedArchVecBasis E degE e s hs c hc k τ₀ liftV mark chart Q basis β idx _ div data.expV
      (fun i => (z i).1) (fun i => (z i).2) (Multiplicative.ofAdd y) i vec
      (fun i => (markedArchChange E liftV Rstar hR τ₀ i).trans (data.lift _).choose_spec.symm) good hvec
#print axioms markedArchBasis
end Q484.HeightFull

