import JActualTower1647LogRows
namespace Q484.Curve
open Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra
variable {F K L : Type} {ι : Type*} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 1600000 in
theorem tower1652LogTuple [Fintype ι] [IsAlgClosed F] [CharZero K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (h0 : ∀ a, ambientEval U (x 0) (hx 0) a = algebraMap K L (algebraMap Γ(X.left, U) K a))
    (S : Set Γ(X.left, U)) (hs : Algebra.adjoin F S = ⊤)
    (hS : ∀ a ∈ S, DifferentiableAt L (fun z => sectionValue U a (x z).left (hx z)) 0)
    (t : Γ(X.left, U))
    (ht : (fun z => sectionValue U t (x z).left (hx z)) =ᶠ[𝓝 0]
      fun z => sectionValue U t (x 0).left (hx 0) + z)
    {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (logMap : G →+ E)
    (f : L → E) (hf : AnalyticAt L f 0)
    (hit : f 0 ∈ Submodule.span L (logMap '' (H : Set G)))
    (proper : Submodule.span L (logMap '' (H : Set G)) ≠ ⊤) (a r : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    {I : Type*} (pt : I → H) (obs : I → E →ₗ[L] L)
    (indep : AlgebraicIndependent F (fun i => obs i (logMap (pt i).val)))
    (pick : (Σ j, Fin (r j) × Fin (a j)) ↪ I)
    (hk : Algebra.trdeg F K ≤ 1)
    (B : ι → Type*) [∀ j, Fintype (B j)]
    (T : E →ₗ[L] (∀ j, B j → Fin (a j) → L)) (inj : Function.Injective T)
    (forward : ∀ z ∈ H, ∀ j b, T (logMap z) j b ∈ Submodule.span L (Set.range
      fun k p => obs (pick ⟨j,k,p⟩) (logMap (pt (pick ⟨j,k,p⟩)).val)))
    (basisPts : Fin (∑ j, Fintype.card (B j) * r j) → H)
    (li : LinearIndependent L (fun i => logMap (basisPts i).val))
    (forms : ∀ j, B j → (Fin (a j) → F) →ₗ[F] Γ(X.left, U))
    (lin : ∀ j b, LinearIndependent F (fun p => forms j b (Pi.single p 1)))
    (ω : L → L) (v : L) (hn : ω 0 ≠ 0) (hω : HasDerivAt ω v 0)
    (diff : ∀ j b p, ∀ᶠ z in 𝓝 0, HasDerivAt (fun w => T (f w) j b p)
      (ω z * sectionValue U (forms j b (Pi.single p 1)) (x z).left (hx z)) z)
    (b₀ : ∀ j, B j)
    (n d m g rank : ℕ) (ha : ∀ j, a j = d * n) (hwidth : ∀ j, r j = m * n)
    (hg : g = Fintype.card ι * n * (d * n))
    (hrank : rank = Fintype.card ι * n * (m * n)) (hgap : rank + 2 ≤ g) :
    ExactIntegralOrder (Submodule.span L (logMap '' (H : Set G))) (localIntegralTaylor f) 1 := by
  classical
  let tuple := fun i => obs i (logMap (pt i).val)
  let M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L :=
    fun j => Matrix.of fun k p => tuple (pick ⟨j,k,p⟩)
  let R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L) :=
    fun j b => (LinearMap.proj b).comp ((LinearMap.proj j).comp T)
  refine tower1647LogRows X U x hx h0 S hs hS t ht H logMap f hf hit proper a r e
    tuple indep pick M (fun _ _ _ => rfl) hk B R forward ?_ ?_ forms ?_ ω v hn hω ?_
    b₀ n d m g rank ha hwidth hg hrank hgap
  · intro y z he
    apply inj
    funext j b
    exact he j b
  · have le : Submodule.span L (Set.range fun i => logMap (basisPts i).val) ≤
        Submodule.span L (logMap '' (H : Set G)) := by
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨_,(basisPts i).property,rfl⟩
    simpa only [finrank_span_eq_card li,Fintype.card_fin] using Submodule.finrank_mono le
  · intro j b
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have he : w = ∑ p, w p • (Pi.single p (1 : F) : Fin (a j) → F) := by
      funext p
      simp [Finset.sum_apply,Pi.single_apply]
    rw [he,map_sum] at hw
    simp only [map_smul] at hw
    funext p
    exact Fintype.linearIndependent_iff.mp (lin j b) w hw p
  · intro j b p
    let l : E →L[L] L := ((LinearMap.proj p).comp (R j b)).toContinuousLinearMap
    letI : CompleteSpace E := FiniteDimensional.complete L E
    filter_upwards [diff j b p,hf.eventually_analyticAt] with z hz ha'
    have hder := l.hasFDerivAt.comp_hasDerivAt z ha'.differentiableAt.hasDerivAt
    exact hder.unique hz

#print axioms tower1652LogTuple
end Q484.Curve
