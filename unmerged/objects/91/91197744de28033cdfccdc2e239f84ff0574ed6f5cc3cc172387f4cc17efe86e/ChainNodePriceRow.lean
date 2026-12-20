import Q484.JointCrystal.ManyNodeActualRow
import Q484.SingleCrystal.ChainTorusOptional
open Q484.Height.MarkedUnit Q484.HeightGrid
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.Crystal WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 5000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open ManyNodeVectorModel
variable {K I Ω : Type} [Field K] [NumberField K] [LinearOrder I] [Fintype I] [Field Ω]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, Fintype (Labels J i)]
local notation "Lab" => Labels J
theorem chainNodePriceRow [Algebra K ℂ] {G : Type} [AddCommGroup G] (M₀ M₁ : ManyNodeVectorModel K) (R : I → M₁.E.points)
    (a₂ a₃ g₂ g₃ : K) (u t : ∀ i, Lab i → K)
    (W₀ W₁ : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H₀ : W₀.Point → ℝ) (H₁ : W₁.Point → ℝ)
    (par₀ : ∀ x y, H₀ (x+y) + H₀ (x-y) = 2*H₀ x + 2*H₀ y)
    (par₁ : ∀ x y, H₁ (x+y) + H₁ (x-y) = 2*H₁ x + 2*H₁ y)
    (r : I → W₁.Point) (marks₀ : ∀ i, Lab i → W₁.Point) (h₀ h₁ : ℝ)
    (diff₀ : ∀ P, |h (markedX P) - 2 * H₀ P| ≤ h₀)
    (diff₁ : ∀ P, |h (markedX P) - 2 * H₁ P| ≤ h₁)
    (height : (markedShort g₂ g₃).Point → ℝ) (cost : ℝ)
    (E : SigmaExtension (markedShort g₂ g₃).Point K)
    (q : ∀ i, J i → (markedShort g₂ g₃).Point) (origin : Nonempty I → ∃ pt : (markedShort g₂ g₃).Point, addOrderOf pt = 0)
    (hq : ∀ i k, q i k ≠ 0) (hr : ∀ i k, markedY (q i k) ≠ 0) (Hfix₀ : Type) [AddCommGroup Hfix₀] (φfix₀ : Hfix₀ →+ (markedShort g₂ g₃).Point)
    (T₀ : ∀ i, J i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ Hfix₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, Hfix₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    (embedK : (markedShort g₂ g₃).Point →+ G) (proj : ℂ →+ G)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = embedK a)
    (realize : ∀ a b c, algebraMap K ℂ ((E.μ a b c).toMul : K) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ g₂ / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F] [Algebra F ℂ]
    (f : F →+* Ω) (model₀ : (((markedShort a₂ a₃).baseChange F).map f).toAffine = W₀)
    (model₁ : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W₁)
    {Z : Type} [AddCommGroup Z] {N d : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (P Q : Z) (hQ : N • Q = P) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I)) (p : Z →+ (I → M₁.E.ambientPoints F))
    (hR : ∀ i, p P i = restrictPoints M₁.E.total (fieldPointArrow K F) (R i))
    (mark : ∀ i, J i → M₁.A.pointsOver F)
    (φ₀ : M₀.A.pointsOver F →+ Point ((markedShort a₂ a₃).baseChange F)) (inj₀ : Function.Injective φ₀)
    (φ₁ : M₁.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F)) (inj₁ : Function.Injective φ₁)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (hn : ∀ i k, (2:ℕ) • mark i k ≠ 0)
    (hu : ∀ i l, markedX (φ₁ (mark i l)) = algebraMap K F (u (.inl i) l))
    (ht : ∀ i l, markedY (φ₁ (mark i l)) = algebraMap K F (t (.inl i) l))
    (hbase : ∀ i, abscissaLift f model₁ (φ₁ (M₁.E.project _
      (restrictPoints M₁.E.total (fieldPointArrow K F) (R i)))) = r i)
    (hP : ∀ i l, abscissaLift f model₁ (φ₁ (mark i l)) = marks₀ (.inl i) l),
      let σ := algebraMap K F
      let j := markedMapPoint σ g₂ g₃
      let B := (markedShort (σ g₂) (σ g₃)).Point
      ∀ (D : SigmaExtension B F) (embedF : B →+ G) (log' : B → ℂ),
      (∀ z, algebraMap F ℂ (σ z) = algebraMap K ℂ z) →
      (∀ a, embedF (j a) = embedK a) → (∀ a, proj (log' a) = embedF a) →
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (log' a) (log' b) (log' c)) →
      (∀ a z, proj z = embedF a → a ≠ 0 → S z ≠ 0) →
      (∀ a z, proj z = embedF a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, proj z = embedF a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
      ∀ hF : B → ℝ, (∀ a, hF (j a) = height a) → (∀ x, 0 ≤ hF x) →
        (∀ (n : ℕ) x, hF (n • x) = (n : ℝ)^2 * hF x) →
        (∀ x y, hF (x+y) + hF (x-y) = 2*hF x + 2*hF y) →
        (∀ x, affineHeight (fun _ : Unit => markedX x) ≤ 2*hF x + cost) →
      let H := M₁.A.pointsOver F
      let basePt := fun z i => M₁.E.project _ (p z i)
      ∀ (φ : H →+ B), Function.Injective φ →
      ∀ (T : ∀ i, J i → Type) [∀ i k, AddCommGroup (T i k)]
        (pr : ∀ i k, T i k →+ H) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
        (s : ∀ i k, H → T i k) (hs : ∀ i k a, pr i k (s i k a) = a)
        (lift : ∀ i k, Z →+ T i k),
      (∀ i k z, pr i k (lift i k z) = basePt z i) →
      (∀ i k a b, κ i k ⟨s i k a + s i k b - s i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i k))) →
      (∀ i k, φ (mark i k) = j (q i k)) →
      ∀ (e : Hfix₀ →+ H) (t : ∀ i k, T₀ i k →+ T i k),
      (∀ a, φ (e a) = j (φfix₀ a)) →
      (∀ i k, t i k (x₀ i k) = lift i k P) →
      (∀ i k a, e (pr₀ i k a) = pr i k (t i k a)) →
      (∀ i k u, t i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map σ.toMonoidHom u))).val) →
      (∀ i k, t i k (s₀ i k (pr₀ i k (x₀ i k))) = s i k (e (pr₀ i k (x₀ i k)))) →
      let tor := fun (m : ZMod N) (z : Z) (_a : Fin 2 → M₀.A.pointsOver F) (b : Fin 2 → H) =>
        hpMarkedTor pr κ s hs (fun i k => lift i k) m z (fun _ => b)
      let base := fun z i => M₁.E.project _ (p z i)
      let ok := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx (manyNodeDoubleGood base mark)
      let a := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx
        (manyNodeDoublePhysical (markedShort a₂ a₃) (markedShort g₂ g₃) base mark φ₀ φ₁
          (vector M₀ M₁ β₀ β₁ p) tor)
      let pt := fun y => point (ok y) (a y)
      let coord := fun y (j : Unit × Q484.Height.MarkedProjection.P Lab) => pt y j.1 j.2 / pt y j.1 (denom Lab j.1)
      ∀ y, jointEnvelope (fun w => ∃ i, coord y i = w) (C*(1+Real.log N)) := by
  obtain ⟨bound,hb,work⟩ := chainTorusOptional height cost E q origin hq hr Hfix₀ φfix₀ T₀ pr₀ κ₀ s₀ hs₀ x₀
    disc embedK proj periods exactness log law realize simple ode
  obtain ⟨C,hC,row⟩ := manyNodeActualRow M₀ M₁ R a₂ a₃ g₂ g₃ u t W₀ W₁ h hh norm H₀ H₁ par₀ par₁
    r marks₀ h₀ h₁ diff₀ diff₁ bound hb
  refine ⟨C,hC,?_⟩
  intro F _ _ _ dec _
  have deq : dec = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst dec
  intro f model₀ model₁ Z _ N d _ _ _ P Q hQ basis β₀ β₁ idx p hR mark φ₀ inj₀ φ₁ inj₁
    compat₀ compat₁ hn hu ht hbase hP σ j B D embedF log' comp comm law' realize' nz hp hy
    hF hbaseF nonneg scale parallelogram comparison H basePt φ inj T instT pr κ s hs lift
    hl hμ he e tr ec tx tp tk ts tor
  letI := instT
  have units := work F D embedF log' comp comm law' realize' nz hp hy hF hbaseF nonneg scale parallelogram
    comparison Z H φ inj mark T pr κ s hs lift basePt hl hμ he P N (M₀.A.pointsOver F) e tr ec tx tp tk ts
  exact row F f model₀ model₁ P Q hQ basis β₀ β₁ idx p hR mark φ₀ inj₀ φ₁ inj₁
    compat₀ compat₁ hn hu ht hbase hP tor units
#print axioms chainNodePriceRow
end Q484.JointCrystal
