import JZCMDeriv
import JACMTors

namespace Q484.JointCrystal

variable {K I : Type*} [NormedField K]

def cmTranslationJet (x y b g : K) (a : Fin 3) (n : ℕ) : K :=
  ![cmJet x y b g n 1 0 0, cmJet x y b g n 0 1 0,
    cmJet x y b g n 0 0 1] a

theorem cmTranslationJet_bound
    (hu : ∀ u v : K, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    (x y b g : K) (M : ℝ) (hM : 1 ≤ M)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hb : ‖b‖ ≤ M) (hg : ‖g/2‖ ≤ M)
    (a : Fin 3) (n : ℕ) : ‖cmTranslationJet x y b g a n‖ ≤ M ^ (1 + n) := by
  have h := cmJet_bound hu x y b g M hM hx hy hb hg n
  fin_cases a
  · exact h 1 0 0
  · exact h 0 1 0
  · exact h 0 0 1

theorem cmTranslation_common_disk
    (hu : ∀ u v : K, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    (x y b : I → K) (g : K) (M P : ℝ) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hx : ∀ i, ‖x i‖ ≤ M) (hy : ∀ i, ‖y i‖ ≤ M)
    (hb : ∀ i, ‖b i‖ ≤ M) (hg : ‖g/2‖ ≤ M)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P ^ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : I, ∀ a : Fin 3, ∀ z : K, ‖z‖ ≤ r →
      (∀ n : ℕ, ‖cmTranslationJet (x i) (y i) (b i) g a n /
        (n.factorial : K) * z ^ n‖ ≤ M * (1 / 2 : ℝ) ^ n) ∧
      (∀ w : K, HasSum (fun n : ℕ => cmTranslationJet (x i) (y i) (b i) g a n /
        (n.factorial : K) * z ^ n) w → ‖w‖ ≤ M) := by
  obtain ⟨r, hr, hd⟩ := cm_torsion_translation_disk hu M P hM hP
    (fun p : I × Fin 3 => cmTranslationJet (x p.1) (y p.1) (b p.1) g p.2)
    (fun p n => cmTranslationJet_bound hu _ _ _ g M hM
      (hx p.1) (hy p.1) (hb p.1) hg p.2 n) hf
  exact ⟨r, hr, fun i a => hd (i, a)⟩

end Q484.JointCrystal
