import Q484.Spectral.ATGTriangle25
namespace Q484.Spectral
open Q484.Tensor
open scoped Classical

theorem ordinaryIsometricLift (extension : atg33Placement25) (comparison : atg34Comparison25)
    (T : ImageTarget) (h : T ∈ n6CompleteTargets) :
    ∃ U ∈ n6CatTargets, geodesics25 U ∧ ∃ e : T.Y → U.Y,
      (∀ a b, U.dist (e a) (e b) = T.dist a b) ∧
      ∀ (S : Type) [Fintype S] (q : S → T.Y)
        (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        U.cost S (e ∘ q) D V = T.cost S q D V := by
  obtain ⟨U,prices,⟨m,c,metric⟩,segments,e,preserves⟩ :=
    extension T h (n6CompleteData T h).full
  obtain ⟨_,_,⟨a⟩,_⟩ := h.2
  have ordinary : U.ordinary := by
    apply prices.ordinary
    intro S _ _
    obtain ⟨Q,_⟩ := h.1.normal S (fun _ => a)
    exact ⟨Q⟩
  have member : U ∈ n6CompleteTargets := ⟨ordinary,m,c,⟨e a⟩,metric⟩
  have cost : ∀ (S : Type) [Fintype S] (q : S → T.Y)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      U.cost S (e ∘ q) D V = T.cost S q D V := by
    intro S _ q D _ V
    by_cases hv : V = 0
    · rw [hv,ordinary.zero,h.1.zero]
    exact preserves S q D V hv
  refine ⟨U,catOfTriangle25 comparison U member segments,segments,e,?_,cost⟩
  intro u v
  let x : Fin 2 → T.Y := ![u,v]
  let D := fun i : Fin 2 => i ∈ ({0,1} : Finset (Fin 2)) → ZMod 2
  let V : (∀ i, D i) → ℂ :=
    fullDiagonal (({0,1} : Finset (Fin 2)) : Set (Fin 2)) (ZMod 2)
  have hu : U.cost (Fin 2) (e ∘ x) D V = U.dist (e u) (e v) :=
    ordinary.wire (e ∘ x) 0 1 (by decide)
  have ht : T.cost (Fin 2) x D V = T.dist u v := h.1.wire x 0 1 (by decide)
  exact hu.symm.trans ((cost (Fin 2) x D V).trans ht)

theorem ordinaryUniformBoundIff (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (distance : S → S → ℝ) (D : S → Type)
    [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ) :
    (∀ T ∈ n6CompleteTargets, ∀ q : S → T.Y, (∀ i j, T.dist (q i) (q j) ≤ distance i j) →
      T.cost S q D V ≤ M) ↔
    (∀ T ∈ n6CatTargets, ∀ q : S → T.Y, (∀ i j, T.dist (q i) (q j) ≤ distance i j) →
      T.cost S q D V ≤ M) := by
  constructor
  · exact fun h T ht => h T (n6CatSubset ht)
  · intro h T ht q hq
    obtain ⟨U,hu,_,e,he,hprice⟩ := ordinaryIsometricLift extension comparison T ht
    rw [← hprice S q D V]
    exact h U hu (e ∘ q) (fun i j => (he (q i) (q j)).trans_le (hq i j))

theorem geodesicUniformBoundIff (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (distance : S → S → ℝ) (D : S → Type)
    [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ) :
    (∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : S → T.Y,
      (∀ i j, T.dist (q i) (q j) ≤ distance i j) → T.cost S q D V ≤ M) ↔
    (∀ T ∈ n6CatTargets, ∀ q : S → T.Y, (∀ i j, T.dist (q i) (q j) ≤ distance i j) →
      T.cost S q D V ≤ M) := by
  constructor
  · intro h T ht q hq
    obtain ⟨U,hu,geo,e,he,hprice⟩ := ordinaryIsometricLift extension comparison T (n6CatSubset ht)
    rw [← hprice S q D V]
    exact h U (n6CatSubset hu) geo (e ∘ q) (fun i j => (he (q i) (q j)).trans_le (hq i j))
  · intro h T ht geo
    exact h T (catOfTriangle25 comparison T ht geo)

#print axioms geodesicUniformBoundIff
#print axioms ordinaryUniformBoundIff
end Q484.Spectral
