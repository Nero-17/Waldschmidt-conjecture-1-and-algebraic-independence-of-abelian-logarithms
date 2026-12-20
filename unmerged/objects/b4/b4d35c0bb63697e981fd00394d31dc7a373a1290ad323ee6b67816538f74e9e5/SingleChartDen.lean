import Q484.SignedFull.SingleChartBound
import Q484.CompareFull.JetDen
import Q484.HeightGrid.NodesCost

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
    (w : (Fin k → Fin d) → K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

local notation "Rows" => (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))

theorem singleChartDen {n : ℕ}
    (hl : ∀ r u i j, clearsGrid n (left r u i j))
    (hr : ∀ t i j, ∃ z : 𝓞 K, (n:K)*jetRight χ q full J J₀ (movingDirection β w) ζ P m t i j =
      algebraMap (𝓞 K) K z)
    (l : SingleAlphabet (Fin k × β) d m) (a b : Rows) :
    clearsGrid n (modelReplacement P full m J J₀ left (fun i => C (w i)) χ ζ q l a b) := by
  cases l with
  | inl p =>
    simp only [modelReplacement,Sum.elim_inl,Matrix.of_apply]
    split_ifs
    · exact hl _ _ _ _
    all_goals exact ⟨0,by simp⟩
  | inr t =>
    have he : modelReplacement P full m J J₀ left (fun i => C (w i)) χ ζ q (.inr t) a b =
        C (jetRight χ q full J J₀ (movingDirection β w) ζ P m t a b) := by
      apply MvPolynomial.funext
      intro y
      have hx := modelReplacement_eval P full m J J₀ left (fun i => C (w i)) χ ζ q y (.inr t)
      simpa only [Matrix.map_apply,eval_C,singleLetters,Sum.elim_inr] using congrFun (congrFun hx a) b
    rw [he]
    obtain ⟨z,hz⟩ := hr t a b
    exact ⟨C z,by rw [← map_mul,hz,map_C]⟩

theorem singleChartJetDen {n c₀ : ℕ} {B : ℝ}
    (hl : ∀ r u i j, clearsGrid n (left r u i j))
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1)
    (hdv : ∀ i j, (c₀:K)*movingDirection β w i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (movingDirection β w i j)‖ ≤ B) (hb : 0 ≤ B)
    (hd : Fintype.card (Fin k × β → G) * c₀ ^ (J + full.card * (m-1)) *
      (J + full.card * (m-1)).factorial ∣ n)
    (l : SingleAlphabet (Fin k × β) d m) (a b : Rows) :
    clearsGrid n (modelReplacement P full m J J₀ left (fun i => C (w i)) χ ζ q l a b) := by
  refine singleChartDen P full m J J₀ left w χ ζ q hl ?_ l a b
  intro t i j
  have hr := (jetDen χ q full J J₀ (movingDirection β w) ζ P m hχ hroot hdv hall hb).1 t i j
  simpa only [map_natCast] using hr (n : 𝓞 K) (Ideal.mem_span_singleton.mpr (Nat.cast_dvd_cast hd))

end Q484.CompareFull
