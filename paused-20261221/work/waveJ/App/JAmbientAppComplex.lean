import JRealAppCost
import JIsometricAppPlane

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

def ambientPlaneCost1454 (T : ImageTarget) (f : ℝ × ℝ → T.Y) : ProbeGlobalCost := by
  intro S inst x D fin V
  exact T.cost S (f ∘ x) D V

theorem ordinaryAmbientPlane1454 (T : ImageTarget) (h : T.ordinary)
    (f : ℝ × ℝ → T.Y) (iso : ∀ a b, T.dist (f a) (f b) = cartesianLength a b) :
    (probeEuclideanTarget (ambientPlaneCost1454 T f)).ordinary := by
  constructor
  · intro a b
    exact (h.nonneg (f a) (f b)).trans_eq (iso a b)
  · intro a
    exact (iso a a).symm.trans (h.self (f a))
  · intro S inst x D fin
    exact h.zero S (f ∘ x) D
  · intro S inst y D fin V hn
    exact h.collapse S (f y) D V hn
  · intro S inst x y D fin V hn
    have ht := h.transport S (f ∘ x) (f ∘ y) D V hn
    refine ht.trans_eq (congrArg (fun z : ℝ => T.cost S (f ∘ x) D V + z)
      (Finset.sum_congr rfl ?_))
    intro i _
    exact congrArg (fun z : ℝ => z * (Real.log (Fintype.card (D i)) / Real.log 2))
      (iso (x i) (y i))
  · intro S inst nt x
    exact h.normal S (f ∘ x)
  · intro r x i j hij
    exact (h.wire (f ∘ x) i j hij).trans (iso (x i) (x j))

theorem ambientComplexPrice1454 (T : ImageTarget) (h : T.ordinary)
    (f : ℝ × ℝ → T.Y) (iso : ∀ a b, T.dist (f a) (f b) = cartesianLength a b)
    (V : Set (ℝ × ℝ)) [Fintype V] (hne : V.Nonempty)
    (D : Type) [Fintype D] [Nonempty D] :
    T.cost V (fun x : V => f x.val) (fun i => i ∈ (Set.univ : Set V) → D)
      (fullDiagonal Set.univ D) = δ V * (Real.log (Fintype.card D) / Real.log 2) := by
  letI : Nonempty V := hne.to_subtype
  have hr : Set.range (fun x : V => x.val) = V := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property, fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
  have hv := actualGlobalDiagonal1444 (ambientPlaneCost1454 T f)
    (ordinaryAmbientPlane1454 T h f iso) (fun x : V => x.val) Subtype.val_injective D
  rw [hr] at hv
  exact hv

theorem ambientComplexNetwork1454 (T : ImageTarget) (h : T.ordinary)
    (f : ℝ × ℝ → T.Y) (iso : ∀ a b, T.dist (f a) (f b) = cartesianLength a b)
    {S J : Type} [Fintype S] [Fintype J] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (I : J → Set S) (hi : ∀ j, (I j).Nonempty) (D : J → Type)
    [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)] :
    (∑ j, T.cost (I j) (fun i : I j => f (p i.val))
      (fun i => i ∈ (Set.univ : Set (I j)) → D j) (fullDiagonal Set.univ (D j))) =
      ∑ j, δ (p '' I j) * (Real.log (Fintype.card (D j)) / Real.log 2) :=
  actualNetworkPrice1444 (ambientPlaneCost1454 T f)
    (ordinaryAmbientPlane1454 T h f iso) p hp I hi D

end
end Q484.Perimeter
