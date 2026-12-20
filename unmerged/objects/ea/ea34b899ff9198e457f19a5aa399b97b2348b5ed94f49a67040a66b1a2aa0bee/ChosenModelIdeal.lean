import Q484.HeightFull.ChosenModelDen
import Q484.HeightFull.ChosenIdealWord
namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
variable {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

local notation "Rows" => (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))

theorem chosenGridPrincipal {n : ℕ} {p : MvPolynomial Vars K} (h : clearsGrid n p) :
    gridIdealClear (Ideal.span {(n : 𝓞 K)}) p := by
  obtain ⟨b,hb⟩ := h
  intro m
  apply idealClears_natCast
  have hm := congrArg (fun z : MvPolynomial Vars K => z.coeff m) hb
  rw [coeff_C_mul,coeff_map] at hm
  rw [hm]
  exact (b.coeff m).property

theorem chosenModelIdeal {c : ℕ} (hc : 0 < c) {E : Ideal (𝓞 K)} (he : E ≠ ⊥)
    (hl : ∀ r u i j, gridIdealClear E (left r u i j))
    (hw : ∀ j, clearsGrid c (w j)) (hroot : ζ ^ N = 1) :
    let T := J + full.card * (m-1)
    let n := Fintype.card (Fin k × β → G) * c ^ T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 K)}
    den ≠ ⊥ ∧ normalizedLogNorm den = normalizedLogNorm E + Real.log (n:ℝ) ∧
    ∀ (l : SingleAlphabet (Fin k × β) d m) (a b : Rows),
      gridIdealClear den (modelReplacement P full m J J₀ left w χ ζ q l a b) := by
  intro T n den
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos Fintype.card_pos (pow_pos hc _)) (Nat.factorial_pos _)
  have hsp : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := natCast_span_ne_bot hn
  refine ⟨mul_ne_zero he hsp,?_,?_⟩
  · have hn' {D : Ideal (𝓞 K)} (h : D ≠ ⊥) : (Ideal.absNorm D : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h)
    rw [← normalizedLogNorm_natCast (K:=K) n]
    unfold den normalizedLogNorm
    rw [map_mul,Nat.cast_mul,Real.log_mul (hn' he) (hn' hsp),add_div]
  intro l a b
  cases l with
  | inl p =>
    apply gridIdealClear.restrict (D:=E) _ Ideal.mul_le_left
    simp only [modelReplacement,Sum.elim_inl,Matrix.of_apply]
    split_ifs
    · exact hl _ _ _ _
    all_goals exact gridIdealClear.zero _
  | inr t =>
    apply gridIdealClear.restrict (D:=Ideal.span {(n : 𝓞 K)}) _ Ideal.mul_le_right
    apply chosenGridPrincipal
    exact chosenModelDen P full m J J₀ (fun _ _ => 0) w χ ζ q
      (fun _ _ _ _ => ⟨0,by simp⟩) hw hroot (dvd_refl n) (.inr t) a b

#print axioms chosenModelIdeal
end Q484.CompareFull

