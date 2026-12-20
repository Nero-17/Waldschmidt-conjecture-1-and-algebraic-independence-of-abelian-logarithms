import Q484.Unnumbered.ControllerAcceptedN7
namespace Q484.Unnumbered
open scoped Classical
noncomputable section
variable {S T M : Type} [Fintype S] [Fintype T] [AddCommMonoid M]
def selectorWeightN7 (decode : S → Option T) (weight : T → M) (s : S) : M :=
  match decode s with
  | none => 0
  | some t => weight t
theorem selectorSumN7 (decode : S → Option T)
    (unique : ∀ t : T, ∃! s : S, decode s = some t)
    (weight : T → M) :
    (∑ s, selectorWeightN7 decode weight s) = ∑ t, weight t := by
  classical
  calc
    (∑ s, selectorWeightN7 decode weight s) =
        ∑ s, ∑ t, if decode s = some t then weight t else 0 := by
      refine Finset.sum_congr rfl ?_
      intro s _
      cases hs : decode s with
      | none => simp [selectorWeightN7, hs]
      | some t => simp [selectorWeightN7, hs, eq_comm]
    _ = ∑ t, ∑ s, if decode s = some t then weight t else 0 := by rw [Finset.sum_comm]
    _ = ∑ t, weight t := by
      refine Finset.sum_congr rfl ?_
      intro t _
      obtain ⟨s,hs,hu⟩ := unique t
      rw [Finset.sum_eq_single s]
      · simp [hs]
      · intro b _ hb
        exact if_neg (fun h => hb (hu b h))
      · simp
abbrev SelectorN7 (m : ℕ) := Σ t : Fin (m + 1), Fin t.val → Bool
def fixedSelectorN7 {k m : ℕ} (h : k ≤ m)
    (w : Fin k → Bool) : SelectorN7 m :=
  ⟨⟨k, Nat.lt_succ_of_le h⟩, w⟩
theorem fixedSelectorN7_injective {k m : ℕ} (h : k ≤ m) :
    Function.Injective (fixedSelectorN7 h) := by
  intro u v e
  exact eq_of_heq (Sigma.mk.inj e).2
def decodeCanonicalN7 (encode : T → S) (s : S) : Option T :=
  if h : ∃ t, encode t = s then some h.choose else none
theorem decodeCanonical_iffN7 (encode : T → S) (inj : Function.Injective encode)
    (s : S) (t : T) : decodeCanonicalN7 encode s = some t ↔ encode t = s := by
  unfold decodeCanonicalN7
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun e => inj (h.choose_spec.trans e.symm)⟩
  next h => simp [show encode t ≠ s from fun e => h ⟨t,e⟩]
theorem canonicalNetworkN7 {n d k m : ℕ} (P : ControllerPlan n d)
    (u : Fin n → Bool) (h : k ≤ m)
    (encode : Option P.V → Fin k → Bool) (inj : Function.Injective encode) :
    (∑ s, selectorWeightN7 (decodeCanonicalN7 (fixedSelectorN7 h ∘ encode))
        (P.finiteOutputN7 u) s) = 1 + ∑ v, ∑ q, P.term v q := by
  suffices hu : ∀ t, ∃! s, decodeCanonicalN7 (fixedSelectorN7 h ∘ encode) s = some t by
    rw [selectorSumN7 _ hu _, P.finiteOutput_eqN7, P.total]
  intro t
  have hi := (fixedSelectorN7_injective h).comp inj
  exact ⟨_, (decodeCanonical_iffN7 _ hi _ t).mpr rfl,
    fun b hb => ((decodeCanonical_iffN7 _ hi b t).mp hb).symm⟩
end
#print axioms canonicalNetworkN7
end Q484.Unnumbered

