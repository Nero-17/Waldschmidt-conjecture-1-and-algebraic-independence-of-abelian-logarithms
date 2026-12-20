import Q484.Height.BaerFrame
import Q484.HeightFull.PullDiagonal
namespace Q484.Height
variable {A H L : Type} [AddCommGroup A] [AddCommGroup H] [Field L]
  (N : ℕ) (s : H →+ A) (θ : H →+ (A × Additive Lˣ))
  (ψ : nPullback N s ≃+ (A × Additive Lˣ))
  (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))

theorem weil_translation_frame
    (hs : Function.Surjective s) (hd : Function.Surjective (pullDiagonal N s))
    (hψ : ∀ x, ψ (pullDiagonal N s x) = θ x)
    (t : killedBy N A)
    (weil : ∀ (a : killedBy N A) (y : H), s y = a.val → N • y = 0 →
      (θ y).2 = (e a t).val) (a : killedBy N A) :
    ∃ (x : nPullback N s) (g : A → Lˣ) (c : Lˣ),
      (ψ x).2.toMul = c * g x.val.1 ∧
      (ψ (x + (pullbackSection N s a).val)).2.toMul = c * g (x.val.1 + a.val) ∧
      (e a (-t)).val.toMul = g x.val.1 / g (x.val.1 + a.val) := by
  choose sec hsec using hs
  let u : A → nPullback N s := fun b => ⟨(b,sec (N • b)),(hsec _).symm⟩
  have hu : u 0 + (pullbackSection N s a).val = u (0 + a.val) := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change sec (N • (0 : A)) + 0 = sec (N • (0 + a.val))
      rw [add_zero,smul_add,show N • a.val = 0 from a.property,add_zero]
  obtain ⟨y,hy⟩ := hd (pullbackSection N s a).val
  have hsy : s y = a.val := congrArg (fun x : nPullback N s => x.val.1) hy
  have hny : N • y = 0 := congrArg (fun x : nPullback N s => x.val.2) hy
  have h : (ψ (pullbackSection N s a).val).2 = (e a t).val := by
    rw [← hy,hψ,weil a y hsy hny]
  refine ⟨u 0,fun b => (ψ (u b)).2.toMul,1,(one_mul _).symm,?_,?_⟩
  · change _ = 1 * (ψ (u (0+a.val))).2.toMul
    rw [one_mul,hu]
  · change (e a (-t)).val.toMul = (ψ (u 0)).2.toMul / (ψ (u (0+a.val))).2.toMul
    rw [← hu, ← inv_div, ← trivialization_ratio N s ψ a (u 0), h,map_neg]
    rfl

end Q484.Height

