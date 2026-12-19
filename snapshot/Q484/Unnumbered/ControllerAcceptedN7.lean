import Q484.Unnumbered.ControllerFiniteOutputN7

namespace Q484.Unnumbered.ControllerRows
open scoped Classical
noncomputable section
variable {bits : ℕ} {Pair : Type} (c : ControllerRows bits Pair) (u : Fin bits → Bool)

abbrev SettingN7 := Pair × (Fin bits → Bool) × (Fin (c.cap+1) → c.State) ×
  (Fin c.slots → Bool) × (Fin c.slots → Bool)

def acceptsN7 (a : c.SettingN7) : Prop :=
  (∀ k, a.2.1 k = u k) ∧
  a.2.2.1 0 = c.init a.2.1 a.1 ∧
  (∀ k : Fin c.cap, a.2.2.1 k.succ = c.step a.1 k.val (a.2.2.1 k.castSucc)) ∧
  (∀ k, a.2.2.2.1 k = c.tape a.1 k) ∧
  (∀ k, a.2.2.2.2 k = a.2.2.2.1 k)

def settingOfN7 (t : c.FiniteRowsN7 u) : c.SettingN7 :=
  (t.pair,t.copy,t.row,t.left,t.right)

theorem settingOfN7_injective : Function.Injective (c.settingOfN7 u) := by
  rintro ⟨q,w,r,x,y,_,_,_,_,_⟩ ⟨q',w',r',x',y',_,_,_,_,_⟩ h
  simp only [settingOfN7, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem acceptsN7_iff (a : c.SettingN7) :
    c.acceptsN7 u a ↔ ∃! t, c.settingOfN7 u t = a := by
  constructor
  · rintro ⟨hr,h0,hs,hp,ha⟩
    refine ⟨⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2,hr,h0,hs,hp,ha⟩,rfl,?_⟩
    intro t ht
    exact c.settingOfN7_injective u ht
  · rintro ⟨t,rfl,_⟩
    exact ⟨t.read,t.start,t.next,t.pin,t.agree⟩

variable {M : Type} [AddCommMonoid M] (weight : c.SettingN7 → M)

def acceptedWeightN7 (a : c.SettingN7) : M :=
  if c.acceptsN7 u a then weight a else 0

theorem rejectedN7 (a : c.SettingN7) (ha : ¬ c.acceptsN7 u a) :
    c.acceptedWeightN7 u weight a = 0 := if_neg ha

theorem acceptedSumN7 [Fintype Pair] [Fintype c.State] :
    (∑ a, c.acceptedWeightN7 u weight a) =
      ∑ t : c.FiniteRowsN7 u, weight (c.settingOfN7 u t) := by
  let S := Finset.univ.image (c.settingOfN7 u)
  have hs : (∑ a ∈ S, c.acceptedWeightN7 u weight a) =
      ∑ a, c.acceptedWeightN7 u weight a := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro a _ ha
    apply c.rejectedN7 u weight
    intro h
    obtain ⟨t,ht,_⟩ := (c.acceptsN7_iff u a).mp h
    exact ha (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht⟩)
  rw [← hs]
  unfold S
  rw [Finset.sum_image (c.settingOfN7_injective u).injOn]
  refine Finset.sum_congr rfl ?_
  intro t _
  exact if_pos (show c.acceptsN7 u (c.settingOfN7 u t) from
    ⟨t.read,t.start,t.next,t.pin,t.agree⟩)

end
#print axioms acceptedSumN7
end Q484.Unnumbered.ControllerRows

namespace Q484.Unnumbered.ControllerPlan
open scoped Classical
variable {n d : ℕ} (P : ControllerPlan n d)

theorem acceptedOutputN7 (u : Fin n → Bool) (v : P.V) [Fintype (P.rows v).State] :
    (2 : ℝ) ^ P.exponent v •
      (∑ a, (P.rows v).acceptedWeightN7 u
        (fun b => P.network v b.1 b.2.2.2.1 b.2.2.2.2) a) =
      P.output u (some v) := by
  rw [(P.rows v).acceptedSumN7, ← P.finiteOutput_eqN7]
  rfl

#print axioms acceptedOutputN7
end Q484.Unnumbered.ControllerPlan
