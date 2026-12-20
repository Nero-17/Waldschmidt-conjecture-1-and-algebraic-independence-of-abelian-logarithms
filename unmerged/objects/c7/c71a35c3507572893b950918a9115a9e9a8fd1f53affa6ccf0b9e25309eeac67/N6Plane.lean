import Q484.Spectral.PositivePlacementData
namespace Q484.HeightFull
open Q484.Spectral Real
open scoped Classical
noncomputable section

/-- Nonzero evaluations of one simultaneous complex extension, as in ATG §6
after Theorem 5.8 and Proposition 3.1. No value at zero is prescribed. -/
structure N6Plane where
  cost : ∀ (S : Type) [Fintype S], (S → ℝ × ℝ) →
    ∀ (D : S → Type) [∀ i, Fintype (D i)], ((∀ i, D i) → ℂ) → ℝ
  collapse : ∀ (S : Type) [Fintype S] (y : (ℝ × ℝ))
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    V ≠ 0 → cost S (fun _ => y) D V = 0
  transport : ∀ (S : Type) [Fintype S] (x y : S → (ℝ × ℝ))
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
    cost S y D V ≤ cost S x D V +
      ∑ i, cartesianLength (x i) (y i) * (log (Fintype.card (D i)) / log 2)
  positive : ∀ (S : Type) [Fintype S] [Nontrivial S] (x : S → (ℝ × ℝ)),
    (∃ i j, 0 < cartesianLength (x i) (x j)) →
    ∃ (Q : OrdinarySystem S) (t : ℝ), 0 < t ∧
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        cost S x D V = t * (log (Q.value D V) / log 2)
  group : ∀ (S : Type) [Fintype S] [Nontrivial S] (x : S → (ℝ × ℝ))
    (I : Type) [Fintype I] (e : I → S) (D : I → Type)
    [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
    cost I (x ∘ e) D V = cost S x (incidenceBasis e D) (incidenceTensor e D V)
  wire : ∀ {r : ℕ} (x : Fin r → (ℝ × ℝ)) (i j : Fin r), i ≠ j →
    cost (Fin r) x (fun u => u ∈ ({i,j} : Finset (Fin r)) → ZMod 2)
      (fullDiagonal (({i,j} : Finset (Fin r)) : Set (Fin r)) (ZMod 2)) = cartesianLength (x i) (x j)


namespace N6Plane
variable (F : N6Plane)
def target : ImageTarget where
  Y := ℝ × ℝ
  dist := cartesianLength
  cost S _ x D _ V := if V = 0 then 0 else F.cost S x D V

theorem data : PositivePlacementData F.target := by
  constructor
  · intro x y
    exact Real.sqrt_nonneg _
  · intro x
    change cartesianLength x x = 0
    simp [cartesianLength]
  · intro S _ x D _
    simp [target]
  · intro S _ y D _ V h
    simpa only [target, if_neg h] using F.collapse S y D V h
  · intro S _ x y D _ V h
    simpa only [target, if_neg h] using F.transport S x y D V h
  · intro S _ _ x hx
    obtain ⟨Q,t,ht,h⟩ := F.positive S x hx
    refine ⟨Q,t,ht,?_⟩
    intro D _ V hv
    simpa only [target, if_neg hv] using h D V hv
  · intro S _ _ x I _ e D _ V hv
    have hn : incidenceTensor e D V ≠ 0 := by
      intro he
      apply hv
      funext v
      exact congrFun he (incidenceEquiv e D v)
    simpa only [target, if_neg hv, if_neg hn] using F.group S x I e D V hv
  · intro r x i j hij
    simpa only [target, if_neg (fullDiagonal_ne_zero _ (ZMod 2))] using F.wire x i j hij

include F in
theorem both : ∃ T : ImageTarget, PositivePlacementData T ∧ T.ordinary ∧
    ∃ p : ℝ × ℝ → T.Y, ∀ x y, T.dist (p x) (p y) = cartesianLength x y := by
  have h : 0 < cartesianLength (0,0) (1,0) := by norm_num [cartesianLength]
  exact ⟨F.target,F.data,F.data.ordinary (positivePlacementSystems F.data
    (show F.target.Y from ((0,0) : ℝ × ℝ)) (show F.target.Y from ((1,0) : ℝ × ℝ)) h),
    fun x => x,fun _ _ => rfl⟩

theorem ordinaryPlane (h : Nonempty N6Plane) :
    ∃ T : ImageTarget, T.ordinary ∧ ∃ p : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (p x) (p y) = cartesianLength x y := by
  obtain ⟨F⟩ := h
  obtain ⟨T,_,ord,p,hp⟩ := F.both
  exact ⟨T,ord,p,hp⟩

#print axioms ordinaryPlane
end N6Plane
end
end Q484.HeightFull
