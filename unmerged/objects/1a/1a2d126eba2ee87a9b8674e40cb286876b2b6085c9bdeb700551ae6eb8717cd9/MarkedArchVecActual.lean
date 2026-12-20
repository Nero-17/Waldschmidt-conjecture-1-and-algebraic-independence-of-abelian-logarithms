import Q484.HeightComplex.VectorOrbitProject
import Q484.HeightFull.MarkedArchVecUniform
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open Q484.Height Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ k, standardObject A e k ⟶ E.total)
    (hs : ∀ k, s k ≫ E.projection = standardMap A e k)
    (c : Fin E.degree → K) (hc : c ≠ 0) (k : Fin E.degree) (σ : F →ₐ[K] ℂ)
    {I : Type} [CharZero F] {G H : Over (Spec (.of K))}
    [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
    (f : I → (G ⟶ E.total)) [∀ i, IsMonHom (f i)]
    (p : H ⟶ A.variety) [IsMonHom p]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap K F))
local notation "Tgt" => schemePoints H (Over.mk (fieldSpecMap K F))
open Q484.Crystal Q484.Mixed ComplexFactor
local notation "Idx" => I ⊕ (Bool × Fin 2)
include deg hs hc in
theorem markedArchVecActual [LinearOrder I] {J : I → Type} (D : MarkedProjectionData G H F J)
    (hf : ∀ i, f i ≫ E.projection = D.baseMap i ≫ p)
    (hp : Function.Injective (mapFieldPoints p : Tgt →+ A.pointsOver F))
    (chart : ∀ x : Tgt, x ≠ 0 → (mapFieldPoints p x).toMul.left
      (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2)
    {N n : ℕ} [NeZero N] (q : Src) (basis : killedBy N Src ≃+ TorsionCoords I N)
    (β : killedBy N Tgt ≃+ ZMod N × ZMod N)
    (idx : Col I (PairIndex I) ≃ Fin n) (a : Src) (hq : N • q = a)
    (expV : ℂ × ℂ →+ E.ambientPoints ℂ) (u : ℂ →+ A.pointsOver ℂ)
    (Z T : I → ℂ) (y : Multiplicative (Fin n → ZMod N)) (i : Idx) (B : F) (δ C : ℝ) :
    let φ := restrictPoints E.total (changeArrow σ)
    let emb := (restrictPoints A.variety (changeArrow σ)).comp (mapFieldPoints p : Tgt →+ _)
    let rows := hpOrbitInput q basis β idx.symm
    let pts := combined (D.base (rows y).2.1) (rows y).2.2
    let inc := vectorPairMap E (algebraMap K ℂ) c
    let sec := vectorLocalAtZero E e s
    (∀ j, gridVectorHom E f φ j a = expV (Z j,T j)) →
    Good pts (marks D.marks) →
    archAway u emb (δ/N) (pts i) →
    (let x := chartVectorLifts E f p e s N (rows y).2.1 (rows y).2.2 i
     ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
       B = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k / algebraMap K F (c k)) →
    (∀ (m r : ℕ), 0 < m → r ≤ m → ∀ b, archAway u emb (δ/m) b →
      ∀ v : ℂ, m • (sec (emb b) + inc v) =
        r • expV (Sum.elim Z (fun _ => 0) i,Sum.elim T (fun _ => 0) i) → ‖v‖ ≤ C * m) →
    ‖σ B‖ ≤ C * N := by
  intro φ emb rows pts inc sec expP good away hv bound
  obtain ⟨hy,tors,ht,he⟩ := gridOrbitVector_actual E f p e s φ hs q basis β idx a hq
  have h := vectorOrbitProject E deg e s hs c hc k σ f p D hf hp chart N
    (rows y).2.1 (rows y).2.2 good i B hv
  have hh := h.trans ((chartVectorLifts_apply E f p e s φ N (rows y).2.1 (rows y).2.2 i).symm.trans (he y i))
  let r := gridPeriodCount I (columnSplit I N (y.toAdd ∘ idx)).1.1.val i
  have hr : r ≤ N := by
    unfold r
    cases i with
    | inl j => exact (ZMod.val_lt _).le
    | inr j => exact Nat.zero_le _
  apply bound N r (Nat.pos_of_ne_zero (NeZero.ne N)) hr _ away
  change N • (vectorLocalAtZero E e s (restrictPoints A.variety (changeArrow σ)
    (mapFieldPoints p (combined (D.base (rows y).2.1) (rows y).2.2 i))) +
    vectorPairMap E (algebraMap K ℂ) c (σ B)) = _
  rw [hh,smul_add,ht,add_zero,smul_comm]
  unfold r
  cases i with
  | inl j => rw [hy,expP]; rfl
  | inr j => simp [gridPeriodCount]
#print axioms markedArchVecActual
end Q484.HeightFull
