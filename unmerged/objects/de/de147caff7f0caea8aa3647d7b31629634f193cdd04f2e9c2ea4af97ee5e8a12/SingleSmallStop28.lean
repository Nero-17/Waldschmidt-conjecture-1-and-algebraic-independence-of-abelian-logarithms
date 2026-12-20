import Q484.HeightFull.Rank61SingleStage
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping
open scoped Classical
theorem singleSmallStop28 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {k : ℕ} (s : A → B) (r : B → A) (hr : Function.LeftInverse r s)
    {h : (Fin k → B) → ℂ} {H : ℤ} {ε : ℝ}
    {F : Set ((Fin k → B) → ℤ)} {P : Set ((Fin k → A) → ℤ)}
    (back : ∀ y ∈ equationSpace ℂ P, (fun b => y (r ∘ b)) ∈ equationSpace ℂ F)
    (stop : ∀ f, (∀ b, |f b| ≤ H) → ‖integralForm ℂ f h‖ < ε →
      ∀ x ∈ equationSpace ℂ F, integralForm ℂ f x = 0)
    (f : (Fin k → A) → ℤ) (hb : ∀ a, |f a| ≤ H)
    (he : ‖integralForm ℂ f (fun a => h (s ∘ a))‖ < ε) :
    ∀ y ∈ equationSpace ℂ P, integralForm ℂ f y = 0 := by
  let g := fun b : Fin k → B => if s ∘ (r ∘ b) = b then f (r ∘ b) else 0
  have ev (L : Type) [Field L] (y : (Fin k → B) → L) :
      integralForm L g y = integralForm L f (fun a => y (s ∘ a)) := by
    let lift := fun a : Fin k → A => s ∘ a
    have inj : Function.Injective lift := fun a b hab => funext fun t => hr.injective (congrFun hab t)
    change (∑ b, (g b : L) * y b) = ∑ a, (f a : L) * y (s ∘ a)
    trans ∑ b ∈ Finset.univ.image lift, (g b : L) * y b
    · symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hn
      have ne : s ∘ (r ∘ b) ≠ b := fun eq => hn (Finset.mem_image.mpr ⟨r ∘ b,Finset.mem_univ _,eq⟩)
      simp [g,ne]
    · rw [Finset.sum_image inj.injOn]
      apply Finset.sum_congr rfl
      intro a _
      have eq : r ∘ (s ∘ a) = a := funext fun t => hr (a t)
      simp only [lift,g,eq,ite_true]
  intro y hy
  have bg (b) : |g b| ≤ H := by
    unfold g
    split
    · exact hb _
    · simpa using (abs_nonneg (f (r ∘ b))).trans (hb (r ∘ b))
  have eq := stop g bg (by rw [ev]; exact he) _ (back y hy)
  rw [ev] at eq
  have hsr : (fun a : Fin k → A => y (r ∘ (s ∘ a))) = y :=
    funext fun a => congrArg y (funext fun t => hr (a t))
  rw [hsr] at eq
  exact eq
#print axioms singleSmallStop28
end Q484.Height
