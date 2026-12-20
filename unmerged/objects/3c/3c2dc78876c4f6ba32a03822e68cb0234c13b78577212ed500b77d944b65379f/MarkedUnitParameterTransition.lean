import Q484.HeightFull.MarkedUnitSigmaUnit
namespace Q484.Height.MarkedUnit
open Filter Topology
noncomputable section
def divisorParameter (S p : ℂ → ℂ) (x z : ℂ) : ℂ :=
  if S x = 0 then p z else 1

theorem parameterUnit {Λ η : ℤ × ℤ →+ ℂ} {S : ℂ → ℂ} (h : SigmaPeriods S Λ η)
    (p : ℂ → ℂ)
    (par : ∀ x, S x = 0 → ∃ a : ℂ → ℂ, AnalyticAt ℂ a x ∧ a x = 1 ∧
      ∀ᶠ z in 𝓝[≠] x, p z = a z * (z-x)) :
    ∃ F : ℂ → ℂ → ℂ, (∀ x, AnalyticAt ℂ (F x) x) ∧ (∀ x, F x x ≠ 0) ∧
      F 0 0 = 1 ∧ (∀ x, S x ≠ 0 → F x x = S x) ∧
      ∀ x, ∀ᶠ z in 𝓝 x, S z ≠ 0 → S z = F x z * divisorParameter S p x z := by
  have one (x : ℂ) : ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x ≠ 0 ∧
      (x = 0 → f x = 1) ∧ (S x ≠ 0 → f x = S x) ∧
      ∀ᶠ z in 𝓝 x, S z ≠ 0 → S z = f z * divisorParameter S p x z := by
    by_cases hx : S x = 0
    · obtain ⟨a,ha,e,ea⟩ := par x hx
      obtain ⟨f,hf,df,nf,ef⟩ := h.sigma_unit x hx
      have na : a x ≠ 0 := by rw [e]; exact one_ne_zero
      refine ⟨fun z => f z / a z,hf.div ha na,div_ne_zero nf na,?_,fun H => (H hx).elim,?_⟩
      · intro ex
        change f x / a x = 1
        rw [df,e,div_one,ex,h.one]
      filter_upwards [ef,eventually_nhdsWithin_iff.mp ea,ha.continuousAt.eventually_ne na] with z hz ez az nz
      have ne : z ≠ x := fun h' => nz (h' ▸ hx)
      rw [divisorParameter,if_pos hx,ez ne,hz,← mul_assoc,div_mul_cancel₀ _ az]
    · refine ⟨S,h.diff.analyticAt _,hx,fun e => (hx (e ▸ h.zero)).elim,fun _ => rfl,?_⟩
      filter_upwards with z _
      rw [divisorParameter,if_neg hx,mul_one]
  choose F a b c d e using one
  exact ⟨F,a,b,c 0 rfl,d,e⟩

theorem parameterTransition {G : Type} [AddCommGroup G]
    {Λ η : ℤ × ℤ →+ ℂ} {S : ℂ → ℂ} (h : SigmaPeriods S Λ η)
    (i : Additive ℂˣ →+ G) (b : ℂ → G) (r : ℂ → ℂ → G)
    (q : ℂ) (hq : S q ≠ 0) (p : ℂ → ℂ)
    (par : ∀ x, S x = 0 → ∃ a : ℂ → ℂ, AnalyticAt ℂ a x ∧ a x = 1 ∧
      ∀ᶠ z in 𝓝[≠] x, p z = a z * (z-x))
    (trans : ∀ x, ∀ᶠ z in 𝓝 x, S z ≠ 0 → S (z+q) ≠ 0 →
      ∃ l : ℂˣ, b z = r x z + i (Additive.ofMul l) ∧
      (l : ℂ) * divisorParameter S p (x+q) (z+q) = divisorParameter S p x z) :
    ∃ U : ℂ → ℂ → ℂ, (∀ x, AnalyticAt ℂ (U x) x) ∧ (∀ x, U x x ≠ 0) ∧ U 0 0 = S q ∧
      ∀ x, ∀ᶠ z in 𝓝 x, S z ≠ 0 → S (z+q) ≠ 0 → ∃ l : ℂˣ,
        b z = r x z + i (Additive.ofMul l) ∧ (l : ℂ) * S (z+q) = U x z * S z := by
  obtain ⟨F,a,n,zero,e,ev⟩ := parameterUnit h p par
  refine ⟨fun x z => F (x+q) (z+q) / F x z,?_,fun x => div_ne_zero (n _) (n _),?_,?_⟩
  · intro x
    exact ((a (x+q)).comp (f := fun z : ℂ => z+q) (analyticAt_id.add analyticAt_const)).div (a x) (n x)
  · dsimp only; rw [zero,div_one,zero_add,e q hq]
  intro x
  have sh : Tendsto (fun z : ℂ => z+q) (𝓝 x) (𝓝 (x+q)) := continuousAt_id.add continuousAt_const
  filter_upwards [trans x,ev x,sh.eventually (ev (x+q)),(a x).continuousAt.eventually_ne (n x)]
    with z t f g nz hz hzq
  obtain ⟨l,hl,ll⟩ := t hz hzq
  refine ⟨l,hl,?_⟩
  dsimp only at g ⊢
  rw [g hzq,f hz,← ll,← mul_assoc (F (x+q) (z+q) / F x z),div_mul_cancel₀ _ nz,mul_left_comm]
#print axioms parameterTransition
end
end Q484.Height.MarkedUnit


