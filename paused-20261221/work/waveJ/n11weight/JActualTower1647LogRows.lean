import JActualTower1647AffineSimple
namespace Q484.Curve
open Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra
variable {F K L : Type} {ι : Type*} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 1600000 in
theorem tower1647LogRows [Fintype ι] [IsAlgClosed F] [CharZero K]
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
    {I : Type*} (tuple : I → L) (indep : AlgebraicIndependent F tuple)
    (pick : (Σ j, Fin (r j) × Fin (a j)) ↪ I)
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (coords : ∀ j k p, M j k p = tuple (pick ⟨j,k,p⟩))
    (hk : Algebra.trdeg F K ≤ 1)
    (B : ι → Type*) [∀ j, Fintype (B j)] (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (forward : ∀ z ∈ H, ∀ j b, R j b (logMap z) ∈ Submodule.span L (Set.range fun k => M j k))
    (separate : ∀ y z : E, (∀ j b, R j b y = R j b z) → y = z)
    (lower : (∑ j, Fintype.card (B j) * r j) ≤
      finrank L (Submodule.span L (logMap '' (H : Set G))))
    (forms : ∀ j, B j → (Fin (a j) → F) →ₗ[F] Γ(X.left, U))
    (ind : ∀ j b, Function.Injective (forms j b))
    (ω : L → L) (v : L) (hn : ω 0 ≠ 0) (hω : HasDerivAt ω v 0)
    (regular : ∀ j b p, (fun z => R j b (deriv f z) p) =ᶠ[𝓝 0]
      fun z => ω z * sectionValue U (forms j b (Pi.single p 1)) (x z).left (hx z))
    (b₀ : ∀ j, B j)
    (n d m g rank : ℕ) (ha : ∀ j, a j = d * n) (hwidth : ∀ j, r j = m * n)
    (hg : g = Fintype.card ι * n * (d * n))
    (hrank : rank = Fintype.card ι * n * (m * n)) (hgap : rank + 2 ≤ g) :
    ExactIntegralOrder (Submodule.span L (logMap '' (H : Set G))) (localIntegralTaylor f) 1 := by
  classical
  have generic : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2) := by
    have heq : (fun s : Σ j, Fin (r j) × Fin (a j) => M s.1 s.2.1 s.2.2) =
        tuple ∘ pick := funext fun s => coords s.1 s.2.1 s.2.2
    rw [heq]
    exact indep.comp pick pick.injective
  let V := Submodule.span L (logMap '' (H : Set G))
  let P := fun j => Submodule.span L (Set.range fun k => M j k)
  have hv (j : ι) (b : B j) : V ≤ (P j).comap (R j b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact forward z hz j b
  let T : V →ₗ[L] (∀ j, B j → P j) := LinearMap.pi fun j => LinearMap.pi fun b =>
    ((R j b).comp V.subtype).codRestrict (P j) (fun z => hv j b z.property)
  have hi : Function.Injective T := by
    intro x y he
    apply Subtype.ext
    apply separate
    intro j b
    exact congrArg Subtype.val (congrFun (congrFun he j) b)
  have hd : finrank L (∀ j, B j → P j) = ∑ j, Fintype.card (B j) * r j := by
    have hp : ∀ j, finrank L (P j) = r j := stackedRowDimension a r e M generic
    rw [Module.finrank_pi_fintype]
    apply Finset.sum_congr rfl
    intro j _
    rw [Module.finrank_pi_fintype]
    simp [hp]
  have heq : finrank L V = finrank L (∀ j, B j → P j) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) (hd.le.trans lower)
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) heq).mp hi
  refine tower1647AffineSimple X U x hx h0 S hs hS t ht H logMap f hf hit proper a r e M
    generic hk B R forward ?_ forms ind ω v hn hω regular b₀ n d m g rank ha hwidth hg hrank hgap
  intro y hy
  obtain ⟨z,hz⟩ := onto (fun j b => ⟨R j b y,hy j b⟩)
  have hz' : z.val = y := separate _ _ fun j b =>
    congrArg Subtype.val (congrFun (congrFun hz j) b)
  exact hz' ▸ z.property

#print axioms tower1647LogRows
end Q484.Curve
