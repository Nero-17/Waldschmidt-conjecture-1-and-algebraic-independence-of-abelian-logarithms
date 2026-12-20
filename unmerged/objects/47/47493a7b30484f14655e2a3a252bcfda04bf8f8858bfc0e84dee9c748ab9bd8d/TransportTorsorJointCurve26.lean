import Q484.CrystalFull.TransportTorsorJointFinite26
import Q484.Crystal.ExceptionNeroFirstResidueSelection
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 5000000
theorem firstJointCurve26 {O O₂ F κ : Type u} [CommRing O] [CommRing O₂] [Field F] [Field κ]
    [Algebra O κ] [Algebra O₂ κ] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F]
    (ρ : O →+* F) (sur : Function.Surjective ρ) (j : F →+* κ)
    (hρ : algebraMap O κ = j.comp ρ) (s : Finset O) (ζ : F)
    (X : WeierstrassCurve.Affine O) (X₂ : WeierstrassCurve.Affine O₂)
    (b : pdInfinityRing X) (e d : X.CoordinateRing)
    (b₂ : pdInfinityRing X₂) (e₂ d₂ : X₂.CoordinateRing)
    (heq : X.map (algebraMap O κ) = X₂.map (algebraMap O₂ κ))
    (hne : (X.map (algebraMap O κ)).Δ ≠ 0)
    (joint : HEq ((traceCurveExtension X κ).infinity b) ((traceCurveExtension X₂ κ).infinity b₂) ∧
      HEq ((traceCurveExtension X κ).affine e) ((traceCurveExtension X₂ κ).affine e₂) ∧
      HEq ((traceCurveExtension X κ).affine d) ((traceCurveExtension X₂ κ).affine d₂)) :
    ∃ k : Subfield κ, Finite k ∧ Function.Surjective (transportPreimageMap (j.comp ρ) k) ∧
      (∀ x ∈ s, x ∈ transportPreimage (j.comp ρ) k) ∧ j ζ ∈ k ∧
      ∃ (Y : WeierstrassCurve.Affine k), Y.IsElliptic ∧
      X.map (algebraMap O κ) = Y.map (algebraMap k κ) ∧
      X₂.map (algebraMap O₂ κ) = Y.map (algebraMap k κ) ∧
    ∃ (B : pdInfinityRing Y) (E D : Y.CoordinateRing),
    ∃ v : Fin 4 → MvPolynomial (Fin 2) k, firstFourEval25 Y B E D v ∧
      firstFourEval25 (X.map (algebraMap O κ)) ((traceCurveExtension X κ).infinity b)
        ((traceCurveExtension X κ).affine e) ((traceCurveExtension X κ).affine d)
        (fun i => map (algebraMap k κ) (v i)) ∧
      firstFourEval25 (X₂.map (algebraMap O₂ κ)) ((traceCurveExtension X₂ κ).infinity b₂)
        ((traceCurveExtension X₂ κ).affine e₂) ((traceCurveExtension X₂ κ).affine d₂)
        (fun i => map (algebraMap k κ) (v i)) := by
  classical
  let t : Finset O := {X.a₁,X.a₂,X.a₃,X.a₄,X.a₆}
  obtain ⟨k,fin,onto,hs,hζ,model⟩ :=
    firstJointFinite26 (p:=p) ρ sur j hρ (s ∪ t) ζ X X₂ b e d b₂ e₂ d₂ joint
  have mem (x : O) (hx : x ∈ t) : algebraMap O κ x ∈ k := by
    rw [hρ]
    exact hs x (Finset.mem_union_right s hx)
  let Y : WeierstrassCurve.Affine k :=
    ⟨⟨algebraMap O κ X.a₁,mem _ (by simp [t])⟩,
     ⟨algebraMap O κ X.a₂,mem _ (by simp [t])⟩,
     ⟨algebraMap O κ X.a₃,mem _ (by simp [t])⟩,
     ⟨algebraMap O κ X.a₄,mem _ (by simp [t])⟩,
     ⟨algebraMap O κ X.a₆,mem _ (by simp [t])⟩⟩
  have eq : X.map (algebraMap O κ) = Y.map (algebraMap k κ) := rfl
  have eq₂ := heq.symm.trans eq
  have hY : Y.Δ ≠ 0 := by
    intro hz
    apply hne
    rw [eq, WeierstrassCurve.map_Δ, hz, map_zero]
  exact ⟨k,fin,onto,fun x hx => hs x (Finset.mem_union_left t hx),hζ,Y,
    ⟨isUnit_iff_ne_zero.mpr hY⟩,eq,eq₂,model Y eq eq₂⟩
#print axioms firstJointCurve26
end Q484.Crystal.NeroFirstCopy
