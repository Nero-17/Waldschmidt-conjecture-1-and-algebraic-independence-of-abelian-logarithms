import Q484.Spectral.SJMetricN7
import Q484.Spectral.N6CanonicalFlux
namespace Q484.Spectral
open scoped Classical
noncomputable section
variable {T : ImageTarget} {S : Type}

def sjPullN7 (T : ImageTarget) (f : S → T.Y) : ImageTarget where
  Y := S
  dist a b := T.dist (f a) (f b)
  cost I _ x := T.cost I (f ∘ x)

theorem sjPullOrdN7 (h : T.ordinary) (f : S → T.Y) : (sjPullN7 T f).ordinary where
  nonneg a b := h.nonneg (f a) (f b)
  self a := h.self (f a)
  zero I _ x D _ := h.zero I (f ∘ x) D
  collapse I _ a D _ V hv := h.collapse I (f a) D V hv
  transport I _ x y D _ V hv := h.transport I (f ∘ x) (f ∘ y) D V hv
  normal I _ _ x := h.normal I (f ∘ x)
  wire x i j hij := h.wire (f ∘ x) i j hij

theorem sjFiniteCompleteN7 [Finite S] [Nonempty S] (h : T.ordinary) (f : S → T.Y)
    (sep : ∀ a b, T.dist (f a) (f b) = 0 → a = b) :
    sjPullN7 T f ∈ n6CompleteTargets := by
  letI m : MetricSpace S := {
    dist := fun a b => T.dist (f a) (f b)
    dist_self := fun a => h.self _
    dist_comm := fun a b => sjDistCommN7 h _ _
    dist_triangle := fun a b c => sjDistTriangleN7 h _ _ _
    eq_of_dist_eq_zero := fun {a b} e => sep a b e }
  have hc : CompleteSpace S := by infer_instance
  exact ⟨sjPullOrdN7 h f,m,hc,‹Nonempty S›,fun _ _ => rfl⟩

theorem sjFinitePlacementN7 [Fintype S] [Nonempty S] (h : T.ordinary) (q : S → T.Y) :
    ∃ U ∈ n6CompleteTargets, ∃ p : S → U.Y,
      (∀ i j, U.dist (p i) (p j) ≤ T.dist (q i) (q j)) ∧
      ∀ (I : Type) [Fintype I] (g : I → S) (D : I → Type) [∀ i, Fintype (D i)]
        (V : (∀ i, D i) → ℂ), V ≠ 0 → T.cost I (q ∘ g) D V ≤ U.cost I (p ∘ g) D V := by
  let s : Setoid S := {
    r := fun i j => T.dist (q i) (q j) = 0
    iseqv := ⟨fun i => h.self _, fun {i j} e => (sjDistCommN7 h (q j) (q i)).trans e,
      fun {i j k} e d => le_antisymm ((sjDistTriangleN7 h (q i) (q j) (q k)).trans
        (by rw [e,d,zero_add])) (h.nonneg _ _)⟩ }
  let p : S → Quotient s := Quotient.mk s
  let f : Quotient s → T.Y := fun a => q a.out
  have hz (i : S) : T.dist (f (p i)) (q i) = 0 :=
    @Quotient.exact S s (p i).out i (Quotient.out_eq (p i))
  have sep (a b : Quotient s) (e : T.dist (f a) (f b) = 0) : a = b :=
    (Quotient.out_eq a).symm.trans ((@Quotient.sound S s a.out b.out e).trans (Quotient.out_eq b))
  haveI : Nonempty (Quotient s) := ⟨p (Classical.arbitrary S)⟩
  refine ⟨sjPullN7 T f, sjFiniteCompleteN7 h f sep, p, ?_, ?_⟩
  · intro i j
    calc
      T.dist (f (p i)) (f (p j)) ≤ T.dist (f (p i)) (q i) + T.dist (q i) (f (p j)) :=
        sjDistTriangleN7 h _ _ _
      _ ≤ T.dist (q i) (q j) := by
        rw [hz, zero_add]
        simpa only [sjDistCommN7 h (q j) (f (p j)), hz, add_zero] using
          sjDistTriangleN7 h (q i) (q j) (f (p j))
  · intro I _ g D _ V hv
    change T.cost I (q ∘ g) D V ≤ T.cost I (f ∘ p ∘ g) D V
    simpa only [Function.comp_apply,hz,zero_mul,Finset.sum_const_zero,add_zero] using
      h.transport I (f ∘ p ∘ g) (q ∘ g) D V hv

#print axioms sjFinitePlacementN7
end
end Q484.Spectral
