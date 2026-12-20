import Q484.JointCrystal.ManyNodeAxisReduce
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

variable {k d m slots J : ℕ} [NeZero d] {β I G K : Type} [Field K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "R" => (Fin k × β)
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))

variable (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
  (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
  (right : UnitSign → Matrix
    (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
    (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)

variable [Group G] [CharZero K] {N : ℕ} [NeZero N]
  (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
  (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
  (M : Fin k × β → Matrix (Fin d) (Fin d) ℂ)

theorem jointFactorsSplitAxis (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a b, q r (a*b) = q r a + q r b)
    (hχmul : ∀ r a b, χ r (a*b) = χ r a * χ r b)
    {bad : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hleft : ∀ r u, ∃ L E : Matrix F F ℂ,
      (left r u).map τ = frequencyIdeal τ χ q hq M J r (Q484.JointCrystal.manyNodeAxisReduce u) + L + E ∧
      L.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε)
    (t : I) (z : Fin k → ℤ) (hz : ∀ a, (z a).natAbs ≤ m) :
    ∃ U : R → Matrix F F K,
      rawLetters T Y idx pick left right (t,.inl z) =
        globalBlocks (fun _ : Y => globalShiftJointField T U) ∧
      ∀ r, ∃ L E : Matrix F F ℂ, (U r).map τ =
        globalShiftIdeal τ J χ q hq M idx (activeShift (activeEmbedding idx (pick t)) z) r +
        L + E ∧ L.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  refine ⟨jointFactors idx (pick t) left z,rfl,?_⟩
  intro r
  by_cases hr : r.2 = (pick t r.1).1
  · obtain ⟨L,E,he,hL,hE⟩ := hleft r (activeFrequency idx (pick t) z r)
    refine ⟨L,E,?_,hL,hE⟩
    simp only [jointFactors, if_pos hr, he, Q484.JointCrystal.manyNodeAxisReduce_active, frequencyIdeal, globalShiftIdeal,
      activeFrequency_val idx (pick t) z hz]
  · refine ⟨0,0,?_,by simp,fun i j => by simpa using hε⟩
    rw [inactiveIdeal idx τ χ q hq M (pick t) z hχ hqmul hχmul r hr J]
    simp only [jointFactors, if_neg hr, add_zero]
    ext i j : 1
    simp [Matrix.one_apply]

open Q484.Compression
def jetRight {σ : Type} [Fintype σ] [DecidableEq σ] (full : Finset σ) (L J : ℕ)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (ζ : K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype P)] (m : ℕ) (a : UnitSign) :=
  globalBlocks (fun y : Subtype P => globalJet full m L J
    (fun i j => (a.val : K) * v i j) χ (ζ ^ a.val) q y.val)


#print axioms jointFactorsSplitAxis
end
end Q484.CompareFull
