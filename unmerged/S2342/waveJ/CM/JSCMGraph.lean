import JSCMDisk
import JSCMTransfer
import JQCMSection
open Finset
namespace Q484.JointCrystal

theorem cm_section_of_disk {K F B G I : Type*} [Field K]
    [NormedField F] [CompleteSpace F] [AddCommGroup B] [AddCommGroup G]
    (arch : K →+* ℂ) (loc : K →+* F)
    (hu : ∀ x y : F, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (n : ℕ) (hn : 2 ≤ n) (label : localTorsion n B ≃ (ZMod n × ZMod n))
    (π : G →+ B) (chart : B → (I → Fˣ) → G)
    (proj : ∀ b, b ≠ 0 → ∀ t, π (chart b t) = b)
    (c : B → B → I → Fˣ)
    (law : ∀ a b, a ≠ 0 → b ≠ 0 → a+b ≠ 0 →
      ∀ t u, chart a t + chart b u = chart (a+b) (t*u*c a b))
    (H : localTorsion n B → I → Fˣ) (q : I → F)
    (data : ∀ a b : localTorsion n B, a ≠ 0 → b ≠ 0 → a+b ≠ 0 →
      ∀ i, ∃ u v w z : ℕ → K, ∃ C R : ℝ,
      0 ≤ R ∧ R * ‖q i‖ < 1 ∧
      (∀ j, ‖loc (u j)‖ ≤ C*R^j ∧ ‖loc (v j)‖ ≤ C*R^j ∧
        ‖loc (w j)‖ ≤ C*R^j ∧ ‖loc (z j)‖ ≤ C*R^j) ∧
      (∀ k, (∑ j ∈ range (k+1), arch (u j) * arch (v (k-j))) =
        ∑ j ∈ range (k+1), arch (w j) * arch (z (k-j))) ∧
      (∑' j, loc (u j) * q i ^ j) =
        (∑' j, loc (z j) * q i ^ j) * (H (a+b) i : F) ∧
      (∑' j, loc (w j) * q i ^ j) =
        (∑' j, loc (v j) * q i ^ j) * ((H a * H b * c a.val b.val) i : F) ∧
      (∑' j, loc (z j) * q i ^ j) ≠ 0 ∧ (∑' j, loc (v j) * q i ^ j) ≠ 0) :
    ∃ s : localTorsion n B →+ G, (∀ b, π (s b) = b.val) ∧
      ∀ b, b ≠ 0 → s b = chart b.val (H b) := by
  apply cm_section_of_chart_series hu n hn label π chart proj H
  intro a b ha hb hab
  have nz (x : localTorsion n B) (hx : x ≠ 0) : x.val ≠ 0 := fun e => hx (Subtype.ext e)
  refine ⟨H a * H b * c a.val b.val, law _ _ (nz a ha) (nz b hb) (nz _ hab) _ _, ?_⟩
  intro i
  obtain ⟨u,v,w,z,C,R,hR,hr,bound,cross,h₁,h₂,hz,hv⟩ := data a b ha hb hab i
  have lim (f : ℕ → K) (hf : ∀ j, ‖loc (f j)‖ ≤ C * R^j) :=
    cm_disk_limit (fun j => loc (f j)) (q i) C R hR hf hr
  refine ⟨fun j => loc (u j)*q i^j, fun j => loc (v j)*q i^j,
    fun j => loc (w j)*q i^j, fun j => loc (z j)*q i^j,
    ∑' j, loc (z j)*q i^j, ∑' j, loc (v j)*q i^j, ?_,
    lim v (fun j => (bound j).2.1), ?_, lim z (fun j => (bound j).2.2.2),
    hz, hv, cm_weighted_triangle arch loc u v w z (q i) cross⟩
  · rw [← h₁]
    exact lim u (fun j => (bound j).1)
  · rw [← h₂]
    exact lim w (fun j => (bound j).2.2.1)

end Q484.JointCrystal
