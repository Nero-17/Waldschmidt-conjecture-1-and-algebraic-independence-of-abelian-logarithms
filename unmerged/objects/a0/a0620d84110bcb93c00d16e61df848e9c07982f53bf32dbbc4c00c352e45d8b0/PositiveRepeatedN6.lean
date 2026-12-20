import Q484.Spectral.PositivePlacementData
import Q484.Spectral.PlacedOrdinary
import Q484.Tensor.ProbeNormalSelector

namespace Q484.Spectral
open Real Q484.Tensor
open scoped Classical
noncomputable section

theorem repeatedBinaryNormalization {I S : Type} [Fintype I] [Fintype S]
    [Nonempty I] (Q : OrdinarySystem S) (p : I → S) (hp : Function.Surjective p) :
    (Q.placedOrdinary p hp).value (fun i => i ∈ (Set.univ : Set I) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) = 2 := by
  rw [probe_univ_diagonal_value, ZMod.card]
  norm_num

private theorem liftPositiveOnImage (T : ImageTarget)
    (group : ∀ (S : Type) [Fintype S] [Nontrivial S] (x : S → T.Y)
      (I : Type) [Fintype I] (e : I → S) (D : I → Type)
      [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      T.cost I (x ∘ e) D V = T.cost S x (incidenceBasis e D) (incidenceTensor e D V))
    {I S : Type} [Fintype I] [Fintype S] [Nontrivial S]
    (y : S → T.Y) (e : I → S) (onto : Function.Surjective e)
    (Q : OrdinarySystem S) (t : ℝ)
    (value : ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      T.cost S y D V = t * (log (Q.value D V) / log 2)) :
    ∀ (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      T.cost I (y ∘ e) D V = t * (log ((Q.placedOrdinary e onto).value D V) / log 2) := by
  intro D _ V hV
  refine (group S y I e D V hV).trans ?_
  refine value (incidenceBasis e D) (incidenceTensor e D V) ?_
  intro h
  apply hV
  funext v
  exact congrFun h (incidenceEquiv e D v)

/-- The character and the positive scale are chosen on the image before
any leg dimensions or tensors are supplied. -/
theorem positiveRepeatedN6 (T : ImageTarget)
    (self : ∀ y, T.dist y y = 0)
    (positive : ∀ (S : Type) [Fintype S] [Nontrivial S] (x : S → T.Y),
      Function.Injective x → (∃ i j, 0 < T.dist (x i) (x j)) →
      ∃ (Q : OrdinarySystem S) (t : ℝ), 0 < t ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
          T.cost S x D V = t * (log (Q.value D V) / log 2))
    (group : ∀ (S : Type) [Fintype S] [Nontrivial S] (x : S → T.Y)
      (I : Type) [Fintype I] (e : I → S) (D : I → Type)
      [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      T.cost I (x ∘ e) D V = T.cost S x (incidenceBasis e D) (incidenceTensor e D V))
    (I : Type) [Fintype I] (x : I → T.Y) (pos : ∃ i j, 0 < T.dist (x i) (x j)) :
    ∃ (Q : OrdinarySystem I) (t : ℝ), 0 < t ∧
      ∀ (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost I x D V = t * (log (Q.value D V) / log 2) := by
  obtain ⟨i,j,hij⟩ := pos
  letI : Fintype ↥(Set.range x) := (Set.finite_range x).fintype
  let e : I → ↥(Set.range x) := fun k => ⟨x k, k, rfl⟩
  have onto : Function.Surjective e := by
    rintro ⟨_,k,rfl⟩
    exact ⟨k,rfl⟩
  letI : Nontrivial ↥(Set.range x) := by
    refine ⟨e i, e j, ?_⟩
    intro h
    have eq : x i = x j := congrArg Subtype.val h
    rw [eq, self] at hij
    exact (lt_irrefl _ hij)
  obtain ⟨Q,t,ht,value⟩ := positive ↥(Set.range x) Subtype.val
    Subtype.val_injective ⟨e i,e j,hij⟩
  refine ⟨Q.placedOrdinary e onto,t,ht,?_⟩
  exact liftPositiveOnImage T group Subtype.val e onto Q t value

#print axioms repeatedBinaryNormalization
#print axioms positiveRepeatedN6
end
end Q484.Spectral

