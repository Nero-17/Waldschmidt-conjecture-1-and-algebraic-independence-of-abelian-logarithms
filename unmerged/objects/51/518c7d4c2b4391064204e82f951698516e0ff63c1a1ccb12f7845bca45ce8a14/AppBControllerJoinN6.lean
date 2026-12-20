import Q484.Unnumbered.ControllerSpectrumN6

namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Perimeter Q484.Spectral
open scoped Classical

private theorem selectProgramN6 {ι : Type} {l : Filter ι}
    {α : ι → Type} [∀ i, Nonempty (α i)] {p : ∀ i, α i → Prop}
    (h : ∃ᶠ i in l, ∃ u, p i u) :
    ∃ f : Filter ι, f.NeBot ∧ f ≤ l ∧ ∃ u : ∀ i, α i, ∀ᶠ i in f, p i (u i) := by
  classical
  let s := {i | ∃ u, p i u}
  let f := l ⊓ principal s
  have hn : f.NeBot := by
    constructor
    intro he
    have hf : ∀ᶠ _i in f, False := by rw [he]; simp
    exact h (eventually_inf_principal.mp hf)
  refine ⟨f,hn,inf_le_left,fun i => if hi : i ∈ s then Classical.choose
    (show ∃ u, p i u from hi) else Classical.arbitrary _, ?_⟩
  apply eventually_inf_principal.mpr
  exact Eventually.of_forall fun i hi => by
    simp only [dif_pos hi]
    exact Classical.choose_spec (show ∃ u, p i u from hi)

/-- Uniform decompositions and a frequent controller witness suffice.
The two estimates are used at the same scale and the same program. -/
theorem appBControllerJoinN6 {ι : Type} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)

    (P : ∀ i, (Fin (h i ^ 2) → Bool) → ControllerPlan (h i ^ 2) (2^(E i)))
    (W : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u : Fin (h i ^ 2) → Bool,
      ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      (∑ s, (P i u).output u s) - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (∃ Q : OrdinarySystem Bool, C ≠ 0 → 2 * (log (Q.value (fun _ => Fin (2^(E i))) (fun x => (C (x false) (x true) : ℂ))) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (second : ∃ᶠ i in l, ∃ u : Fin (h i ^ 2) → Bool,
      ∀ x y, ∃ a : ℤ,
      |(∑ v, ∑ q, (P i u).term v q) x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤
        1/(2:ℝ)^(19*E i)) :
    False := by
  obtain ⟨f,hf,le,program,active⟩ := selectProgramN6 second
  letI : f.NeBot := hf
  refine controller_output_spectrumN6 h E B (hh.mono_left le) r (hr.mono le)
    (he.filter_mono le) k K (hb.filter_mono le) hd program P W ?_ active
  exact (first.filter_mono le).mono fun i hi => hi (program i)

#print axioms appBControllerJoinN6
end Q484.Unnumbered
