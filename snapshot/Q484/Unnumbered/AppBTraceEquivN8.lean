import Q484.Unnumbered.ControllerOriginalN7
import Q484.Unnumbered.ControllerSelectorN7

namespace Q484.Unnumbered.ControllerRows
open scoped Classical
noncomputable section

variable {n m k : ℕ} {Pair : Type} (c : ControllerRows n Pair) (u : Fin n → Bool)

/-- The original accepted configurations retain the guessed pair, even
when distinct guesses have identical messages. -/
def acceptedPairN8 : {a : c.SettingN7 // c.acceptsN7 u a} ≃ Pair where
  toFun a := a.val.1
  invFun q :=
    ⟨c.settingOfN7 u (c.finiteRunN7 u q),
      (c.acceptsN7_iff u _).mpr
        ⟨c.finiteRunN7 u q, rfl, fun _ h => c.settingOfN7_injective u h⟩⟩
  right_inv _ := rfl
  left_inv a := by
    obtain ⟨t, ht, _⟩ := (c.acceptsN7_iff u a.val).mp a.property
    apply Subtype.ext
    change c.settingOfN7 u (c.finiteRunN7 u a.val.1) = a.val
    rw [← ht]
    exact congrArg (c.settingOfN7 u) ((c.finiteDecodeN7 u).left_inv t)

variable [Fintype Pair] (h : k ≤ m) (encode : Pair → Fin k → Bool)

/-- Only the exact-length, canonical words are admitted. -/
def legalWordN8 (s : SelectorN7 m) : Prop :=
  ∃ q, decodeCanonicalN7 (fixedSelectorN7 h ∘ encode) s = some q

def legalPairWordN8 (inj : Function.Injective encode) :
    Pair ≃ {s : SelectorN7 m // legalWordN8 h encode s} := by
  let f := fixedSelectorN7 h ∘ encode
  have hi : Function.Injective f := (fixedSelectorN7_injective h).comp inj
  let send : Pair → {s : SelectorN7 m // legalWordN8 h encode s} :=
    fun q => ⟨f q, q, (decodeCanonical_iffN7 f hi _ q).mpr rfl⟩
  refine Equiv.ofBijective send ⟨fun _ _ e => hi (congrArg Subtype.val e), ?_⟩
  rintro ⟨s, q, hq⟩
  exact ⟨q, Subtype.ext ((decodeCanonical_iffN7 f hi s q).mp hq)⟩

def traceWordN8 (inj : Function.Injective encode) :
    {a : c.SettingN7 // c.acceptsN7 u a} ≃
      {s : SelectorN7 m // legalWordN8 h encode s} :=
  (c.acceptedPairN8 u).trans (legalPairWordN8 h encode inj)

theorem traceWordReadN8 (inj : Function.Injective encode)
    (a : {a : c.SettingN7 // c.acceptsN7 u a}) :
    (c.traceWordN8 u h encode inj a).val = fixedSelectorN7 h (encode a.val.1) ∧
    a.val.2.1 = u ∧ a.val.2.2.2.1 = c.tape a.val.1 ∧
    a.val.2.2.2.2 = c.tape a.val.1 :=
  ⟨rfl, funext a.property.1, funext a.property.2.2.2.1,
    (funext a.property.2.2.2.2).trans (funext a.property.2.2.2.1)⟩

theorem traceWordSumN8 [Fintype c.State]
    (inj : Function.Injective encode) {M : Type} [AddCommMonoid M]
    (weight : SelectorN7 m → M) :
    (∑ a : {a : c.SettingN7 // c.acceptsN7 u a},
      weight (fixedSelectorN7 h (encode a.val.1))) =
      ∑ s : {s : SelectorN7 m // legalWordN8 h encode s}, weight s.val :=
  Equiv.sum_comp (c.traceWordN8 u h encode inj) (fun s => weight s.val)

end
#print axioms traceWordSumN8
end Q484.Unnumbered.ControllerRows

namespace Q484.Unnumbered.PinsActualN7
open scoped Classical
noncomputable section
variable (D : PinsActualN7) {n : ℕ} (rows : ∀ v, ControllerRows n (D.Legal v))
  (u : Fin n → Bool)

/-- The public selector chooses v, not the old selector of the side trace.
The fibre still counts every admissible selector/descriptor pair. -/
def actualTraceEquivN8 (v : D.V) :
    {a : (rows v).SettingN7 // (rows v).acceptsN7 u a} ≃
      {q : D.Selector × D.Descriptor //
        D.accepted q.1 q.2 ∧ D.old q.1 + D.shift q.2 = D.requested v} :=
  (rows v).acceptedPairN8 u

theorem actualTraceSumN8 (v : D.V) [Fintype (rows v).State]
    {M : Type} [AddCommMonoid M] (weight : D.Legal v → M) :
    (∑ a : {a : (rows v).SettingN7 // (rows v).acceptsN7 u a}, weight a.val.1) =
      ∑ q : D.Legal v, weight q :=
  Equiv.sum_comp (D.actualTraceEquivN8 rows u v) weight

/-- Each public setting has exactly one legal word; its accepted side
configurations are indexed independently by the old pair. -/
theorem publicTraceN8 {k m : ℕ} (h : k ≤ m)
    (encode : Option D.V → Fin k → Bool) (inj : Function.Injective encode)
    (v : D.V) (q : D.Legal v) :
    ∃! z : SelectorN7 m × (rows v).SettingN7,
      decodeCanonicalN7 (fixedSelectorN7 h ∘ encode) z.1 = some (some v) ∧
      (rows v).acceptsN7 u z.2 ∧ z.2.1 = q := by
  have hi := (fixedSelectorN7_injective h).comp inj
  let e := D.actualTraceEquivN8 rows u v
  refine ⟨⟨fixedSelectorN7 h (encode (some v)), (e.symm q).val⟩,
    ⟨(decodeCanonical_iffN7 _ hi _ _).mpr rfl, (e.symm q).property,
      e.apply_symm_apply q⟩, ?_⟩
  rintro ⟨s,a⟩ ⟨hs,ha,hq⟩
  apply Prod.ext
  · exact ((decodeCanonical_iffN7 _ hi s (some v)).mp hs).symm
  · have eq : (⟨a,ha⟩ : {b // (rows v).acceptsN7 u b}) = e.symm q :=
      e.injective (show e ⟨a,ha⟩ = e (e.symm q) from hq.trans (e.apply_symm_apply q).symm)
    exact congrArg Subtype.val eq

end
#print axioms actualTraceSumN8
#print axioms publicTraceN8
end Q484.Unnumbered.PinsActualN7
