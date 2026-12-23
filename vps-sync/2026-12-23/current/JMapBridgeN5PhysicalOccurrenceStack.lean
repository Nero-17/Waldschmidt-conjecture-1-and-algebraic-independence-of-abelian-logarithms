import N5InnerPhysicalReindex
import N5FullToInnerQuotient
import N5OccurrenceQuotientFactor

namespace Q484.Tensor
open Module Q484.Compression Q484.Smooth
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

/-- Conditional input to Q484Recovery099, at the common right factor of the
two row families (JV10Inner1720 / N5RectFactor). At the call after
Q484Recovery088, instantiate u, box, direction, differential and the budget
from the same box. Replace p₁,p₂ by its physical occurrences, r₁,r₂ by its
readouts, and read₁,read₂,cover by their readout and joint coverage proofs.
Eliminate these seven occurrence parameters at the call to n5PhysicalOccurrenceStack.
Keep repeated occurrences. For the station labels of Q484Recovery108 use
stationCoordinateRank108 with the same labels and inner jets. Pass the
common quotient, π and the rank identity to Q484Recovery103 at the
innerQuotient1802 / innerStationRank1720 join before N5Factor. Recheck
these calls against the restored declarations, including all parameters. -/
theorem n5PhysicalOccurrenceStack (L R : ℕ)
    {K E T : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup T] [Module K T]
    (hd : 0 < (fullᶜ).card) (hJ : 0 < J)
    (budget : R^18 * ((fullᶜ).card * (L^k*m)) ≤ J)
    (box : Submodule K E) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (n5JetAmbient u → K)))
    {I₁ I₂ : Type*} (p₁ : I₁ → n5PhysicalInner u L) (p₂ : I₂ → n5PhysicalInner u L)
    (r₁ : I₁ → box →ₗ[K] K) (r₂ : I₂ → box →ₗ[K] K)
    (read₁ : ∀ i (x : box), r₁ i x = differential direction x.val (n5PhysicalReindex u L (p₁ i)).val)
    (read₂ : ∀ i (x : box), r₂ i x = differential direction x.val (n5PhysicalReindex u L (p₂ i)).val)
    (cover : ∀ x, x ∈ Set.range p₁ ∨ x ∈ Set.range p₂) :
    letI := u.finΛ
    letI := u.decΛ
    let F := (↥full → u.Λ × Fin m) × (W × (Fin k → Fin N))
    let e := n5PhysicalReindex u L
    let left := fun i => (e (p₁ i)).val
    let right := fun i => (e (p₂ i)).val
    let tensor := (differential direction).comp box.subtype
    let row := fun z => (LinearMap.proj z : (n5JetAmbient u → K) →ₗ[K] K).comp tensor
    let physical := LinearMap.pi (fun x => row (e x).val)
    let S := LinearMap.ker (LinearMap.pi (fun z : n5ProjectedInner u L => row z.val))
    let H := LinearMap.ker tensor
    let stack := (LinearMap.pi r₁).prod (LinearMap.pi r₂)
    (∀ z : n5JetAmbient u, z.2.val ∈ jetIndices (fullᶜ).card (J-L^k*m) →
      z ∈ Set.range left ∨ z ∈ Set.range right) ∧
    LinearMap.ker stack = LinearMap.ker physical ∧ LinearMap.ker physical = S ∧ H ≤ S ∧
    ∃ (π : (box ⧸ H) →ₗ[K] (box ⧸ S))
      (g : I₁ ⊕ I₂ → (box ⧸ S) →ₗ[K] K)
      (b : I₁ ⊕ I₂ → (box ⧸ H) →ₗ[K] K),
      Function.Surjective π ∧ π.comp H.mkQ = S.mkQ ∧
      (∀ i, (g (.inl i)).comp S.mkQ = r₁ i) ∧
      (∀ j, (g (.inr j)).comp S.mkQ = r₂ j) ∧
      (∀ i, (b (.inl i)).comp H.mkQ = r₁ i) ∧
      (∀ j, (b (.inr j)).comp H.mkQ = r₂ j) ∧
      (∀ z, b z = (g z).comp π) ∧
      (∀ f : I₁ ⊕ I₂ → (box ⧸ S) →ₗ[K] K,
        (∀ i, (f (.inl i)).comp S.mkQ = r₁ i) →
        (∀ j, (f (.inr j)).comp S.mkQ = r₂ j) → f = g) ∧
      finrank K (box ⧸ S) = finrank K (LinearMap.range stack) ∧
      finrank K (LinearMap.range stack) + finrank K (LinearMap.ker π) =
        finrank K (LinearMap.range tensor) ∧
      finrank K (LinearMap.range stack) ≤ finrank K (LinearMap.range tensor) ∧
      R^18 * finrank K (LinearMap.range tensor) ≤
        R^18 * finrank K (LinearMap.range stack) + Fintype.card F * (jetIndices (fullᶜ).card J).card ∧
      R^18 * finrank K (LinearMap.ker π) ≤ Fintype.card F * (jetIndices (fullᶜ).card J).card := by
  letI := u.finΛ
  letI := u.decΛ
  intro F e left right tensor row physical S H stack
  have hc (z : n5JetAmbient u) (hz : z.2.val ∈ jetIndices (fullᶜ).card (J-L^k*m)) :
      z ∈ Set.range left ∨ z ∈ Set.range right := by
    let a : n5ProjectedInner u L := ⟨z,hz⟩
    rcases cover (e.symm a) with ⟨i,hi⟩ | ⟨j,hj⟩
    · left
      exact ⟨i,congrArg Subtype.val ((congrArg e hi).trans (e.apply_symm_apply a))⟩
    · right
      exact ⟨j,congrArg Subtype.val ((congrArg e hj).trans (e.apply_symm_apply a))⟩
  have hk : LinearMap.ker stack = LinearMap.ker physical := by
    apply le_antisymm
    · intro x hx
      have h : stack x = 0 := LinearMap.mem_ker.mp hx
      apply LinearMap.mem_ker.mpr
      funext a
      rcases cover a with ⟨i,rfl⟩ | ⟨j,rfl⟩
      · exact (read₁ i x).symm.trans (congrFun (congrArg Prod.fst h) i)
      · exact (read₂ j x).symm.trans (congrFun (congrArg Prod.snd h) j)
    · intro x hx
      have h : physical x = 0 := LinearMap.mem_ker.mp hx
      apply LinearMap.mem_ker.mpr
      apply Prod.ext
      · funext i
        exact (read₁ i x).trans (congrFun h (p₁ i))
      · funext j
        exact (read₂ j x).trans (congrFun h (p₂ j))
  have hs : LinearMap.ker physical = S :=
    (n5InnerPhysicalReindex u L box direction differential).2.2.2.2
  have hl (i : I₁) : (left i).2.val ∈ jetIndices (fullᶜ).card (J-L^k*m) := (e (p₁ i)).property
  have hr (j : I₂) : (right j).2.val ∈ jetIndices (fullᶜ).card (J-L^k*m) := (e (p₂ j)).property
  have a₁ : (fun i => row (left i)) = r₁ :=
    funext fun i => LinearMap.ext fun x => (read₁ i x).symm
  have a₂ : (fun j => row (right j)) = r₂ :=
    funext fun j => LinearMap.ext fun x => (read₂ j x).symm
  have st : (LinearMap.pi (fun i => row (left i))).prod
      (LinearMap.pi (fun j => row (right j))) = stack := by
    rw [a₁,a₂] <;> rfl
  obtain ⟨le,π,b,g,sur,proj,b₁,b₂,g₁,g₂,comp,dim,loss⟩ :=
    n5FullToInnerQuotient (F := F) (fullᶜ).card J L k m R hd hJ budget
      box direction differential left right hl hr
  obtain ⟨⟨g',_,_,_,_,_,uniq⟩,rank⟩ :=
    n5OccurrenceQuotientFactor (F := F) (fullᶜ).card J L k m R hd hJ budget
      box direction differential left right hl hr
  obtain ⟨he,hlo,hhi⟩ := rank hc
  have same : finrank K (box ⧸ S) = finrank K (LinearMap.range stack) := by
    rw [← st]
    exact he
  refine ⟨hc,hk,hs,le,π,g,b,sur,proj,?_,?_,?_,?_,comp,?_,same,?_,?_,?_,loss hc⟩
  · exact fun i => (g₁ i).trans (congrFun a₁ i)
  · exact fun j => (g₂ j).trans (congrFun a₂ j)
  · exact fun i => (b₁ i).trans (congrFun a₁ i)
  · exact fun j => (b₂ j).trans (congrFun a₂ j)
  · intro f hf₁ hf₂
    exact (uniq f (fun i => (hf₁ i).trans (congrFun a₁ i).symm)
      (fun j => (hf₂ j).trans (congrFun a₂ j).symm)).trans (uniq g g₁ g₂).symm
  · rw [← same]
    exact dim
  · rw [← same]
    exact hlo
  · rw [← same]
    exact hhi

#print axioms n5PhysicalOccurrenceStack
end
end Q484.Tensor
