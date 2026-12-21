import Q484.Smooth.FourierLetterAction
import Q484.CompareFull.ExpandAlphabet

namespace Q484.MovingCompare
open Q484.Smooth Q484.CompareFull Q484.Stopping Matrix
open Q484.Upper Q484.Compression Q484.Corners Q484.Arch
open scoped Classical
set_option maxHeartbeats 15000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k₁ : ℕ} {β Ξ G K : Type} [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    {d N k m J J₀ : ℕ} [NeZero N]
local notation "P₁" => ↥((fullSelectionIndices (Fin k₁) (β × Fin d))ᶜ)
local notation "F₁" => collapsedFull P₁ (Fin k₁ → β)

theorem pairChartFourierN7 (S : AddSubgroup ((Fin k₁ → Fin d) → ZMod N))
    (P₀ : (↥(allSelections (Fin k₁) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (τ : K →+* ℂ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ) (admissible : Ξ → Prop)
    (Z₀ : Ξ × (Fin k₁ × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections (Fin k₁) (β × Fin d)) → (P₁ ⊕ (Fin k₁ → β)) → K)
    (χ : Fin k₁ × β → G → G →* Kˣ) (ζ : K) (Q qG : Fin k₁ × β → G → Fin d → ZMod N)
    (hqG : ∀ a, Function.Bijective (qG a))
    (M D : Fin k₁ → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ t, D t * M t = 1)
    (e : Fin k ≃ Fin k₁ × β × Fin d)
    (p : Subtype P₀ ≃ Subtype (allowedLabels β (S : Set ((Fin k₁ → Fin d) → ZMod N))))
    (hqmul : ∀ r a c, qG r (a * c) = qG r a + qG r c)
    (hχ : ∀ r a c, χ r (a * c) = χ r a * χ r c)
    (r side bad L : ℕ) (hbad : bad * r ^ 8 ≤ Fintype.card G)
    (hr : 4 * r^3 * Fintype.card (Fin k₁ × β) ≤ r^8)
    (hp : 0 < side) (hs : side ≤ N) (hb : 4 * r^3 * (4*k*L) ≤ side)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hm : (1 : ℝ) ^ Fintype.card (Fin k₁ × β) ≤ bound)
    {B ε δ : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (Fin k₁ × β) : ℝ) * ε * (B + ε)^(Fintype.card (Fin k₁ × β) - 1) ≤ δ)
    (hinj : ∀ a, Function.Injective (χ a))
    {m₀ bad₀ : ℕ}
    (Z : BoundedFrequency d m₀ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (split : ∀ a u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (Z u).map τ = frequencyIdeal τ χ qG hqG (fun r => M r.1) J₀ a u + A + E ∧
      A.rank ≤ bad₀ ∧ ∀ i j, ‖E i j‖ ≤ ε)
    (hrank : bad₀ ≤ bad * (jetIndices d J₀).card)
    (data : ∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      ∃ (pick : Fin k₁ → β × Fin d) (z : Fin k₁ → ℤ),
        (∀ i, (z i).natAbs ≤ m₀) ∧ ∀ a,
        Z₀ (l,a) = jointFactors e pick (fun _ => Z) z a ∧
        -(activeFrequency (m := m₀) e pick z a).val ∈ retainedModes d L ∧
        ∀ i j, ‖globalShiftIdeal τ J₀ χ qG hqG (fun r => M r.1) e
          (activeShift (activeEmbedding e pick) z) a i j‖ ≤ B) :
    BoxAction (m := m) (J := J) (J₀ := J₀) S P₀ τ
      (letterBlocks P₀ F₁ m J J₀ letter s Z₀ w χ ζ Q) letter admissible χ qG hqG M D e p
      r side bound δ := by
  refine fourierLetterAction (m := m) (J := J) S P₀ τ letter s admissible Z₀ w χ ζ Q
    qG hqG M D hDM e p hqmul hχ r side bad L hbad hr hp hs hb hbound hm hB hε hδ ?_
  intro l hl f hf a
  obtain ⟨pick,z,hz,ha⟩ := data l hl f hf
  obtain ⟨heq,hu,hentry⟩ := ha a
  let u := activeFrequency (m := m₀) e pick z a
  let c := fun t : Fin d → ℤ => if t = -u.val then (1 : ℂ) else 0
  have hc : (∑ t ∈ retainedModes d L, ‖c t‖) ≤ (1 : ℝ) := by
    rw [Finset.sum_eq_single_of_mem (-u.val) hu]
    · simp [c]
    · intro t _ ht
      simp [c, ht]
  have hreg : fourierRegister τ J₀ (χ a) (qG a) (hqG a) (M a.1) L c =
      globalShiftIdeal τ J₀ χ qG hqG (fun r => M r.1) e
        (activeShift (activeEmbedding e pick) z) a := by
    unfold fourierRegister
    rw [Finset.sum_eq_single_of_mem (-u.val) hu]
    · simp only [c, eq_self_iff_true, if_true, one_smul, fourierRegisterMode, globalShiftIdeal,
        Pi.neg_apply, Int.cast_neg, u, activeFrequency_val e pick z hz]
    · intro t _ ht
      simp [c, ht]
  refine ⟨c,hc,?_⟩
  dsimp only
  rw [hreg, heq]
  refine ⟨hentry,?_⟩
  by_cases ha' : a.2 = (pick a.1).1
  · obtain ⟨A,E,he,hA,hE⟩ := split a u
    refine ⟨A,E,?_,hA.trans hrank,hE⟩
    rw [jointFactors, if_pos ha']
    change (Z u).map τ = _
    rw [he]
    simp only [frequencyIdeal, globalShiftIdeal, u, activeFrequency_val e pick z hz]
  · refine ⟨0,0,?_,by simp,fun i j => by simpa using hε⟩
    rw [inactiveIdeal e τ χ qG hqG (fun r => M r.1) pick z hinj hqmul hχ a ha' J₀]
    simp only [jointFactors, if_neg ha', add_zero]
    ext i j : 1
    simp [Matrix.one_apply]

#print axioms pairChartFourierN7
end Q484.MovingCompare
