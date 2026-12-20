import Q484.Katz.Entry77JetTargetBudget
import Q484.CrystalFull.JetHeightField
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Signed.Direct MvPolynomial
open Q484.HeightGrid Q484.Smooth Q484.Local Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {L : Type} [Field L] [NumberField L] {d : ℕ}

theorem gridTargetBounds {I : Type} [Finite I] (f : I → L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ψ : L →+* ℂ) i, ‖ψ (f i)‖ ≤ A := by
  obtain ⟨A,hA⟩ := (Set.finite_range (fun t : (L →+* ℂ) × I => ‖t.1 (f t.2)‖)).bddAbove
  exact ⟨max 0 A,le_max_left _ _,fun ψ i => (hA (Set.mem_range_self (ψ,i))).trans (le_max_right _ _)⟩

theorem gridTargetIntegral {I : Type} [Finite I] (f : I → L) :
    ∃ s : ℕ, 0 < s ∧ ∀ (F : Type) [Field F] [Algebra L F] (i : I),
      IsIntegral ℤ ((s:F)*algebraMap L F (f i)) := by
  obtain ⟨s,hs,h⟩ := jetField_clear f
  refine ⟨s,hs,?_⟩
  intro F _ _ i
  have hi : IsIntegral ℤ ((s:L)*f i) := h i
  simpa only [IsScalarTower.coe_toAlgHom',map_mul,map_natCast] using
    hi.map (IsScalarTower.toAlgHom ℤ L F)

theorem gridTargetUniform (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L) :
    ∃ (A G : ℝ) (s g : ℕ), 0 ≤ A ∧ 0 ≤ G ∧ 0 < s ∧ 0 < g ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] (U Y : Type)
    (v : Y → Values (F:=F) Entry77Labels)
    (q : U → MvPolynomial Entry77Vars L) (B J D : ℕ) {H : ℝ}
    (hH : 0 ≤ H) (hB : 1 ≤ B)
    (hd : ∀ u, (q u).totalDegree ≤ D)
    (hq : ∀ (ψ : L →+* ℂ) u, simplexMass (MvPolynomial.map ψ (q u)) ≤ H)
    (hx : ∀ (σ : F →+* ℂ) y, ‖σ (v y).X‖ ≤ (B:ℝ))
    (hw : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).W i)‖ ≤ (B:ℝ))
    (hw' : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).W' i)‖ ≤ (B:ℝ))
    (hb : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).B i)‖ ≤ (B:ℝ))
    (b z : ℕ) (hb₀ : 0 < b) (hz₀ : 0 < z)
    (hqI : ∀ u, C (b:L)*q u ∈ jetIntegral _ (integralClosure ℤ L).toSubring)
    (hxI : ∀ y, IsIntegral ℤ ((z:F)*(v y).X))
    (hwI : ∀ y i, IsIntegral ℤ ((z:F)*(v y).W i))
    (hw'I : ∀ y i, IsIntegral ℤ ((z:F)*(v y).W' i))
    (hbI : ∀ y i, IsIntegral ℤ ((z:F)*(v y).B i)),
    let archT := (((d:ℝ)+1)*(1+Fintype.card Entry77Aug * ((6+G)*(2*A)) * ((D+J*3:ℕ):ℝ)))^J * H *
        (B:ℝ)^(D+J*3)
    let poly := fun u y => entry77JetTargetPoly (v y) g₂ a (MvPolynomial.map (algebraMap L F) (q u))
    let den := b*(s*g)^J*J.factorial*z^(D+J*3)
    0 ≤ archT ∧
    (∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ J) ∧
    (∀ (τ : F →+* ℂ) u y k, (∑ i,k i) ≤ J → ∀ m, ‖τ ((poly u y k).coeff m)‖ ≤ archT) ∧
    jointEnvelope (fun x => ∃ u y k, (∑ i,k i) ≤ J ∧ ∃ m, (poly u y k).coeff m = x)
      (Real.log den + Real.log (max 1 archT)) := by
  let f : Fin d ⊕ ((Fin d × Entry77Axes) ⊕ (Fin d × Entry77Axes)) → L :=
    Sum.elim (fun j => (a j).scalar) (Sum.elim (fun t => (a t.1).z t.2) (fun t => (a t.1).t t.2))
  obtain ⟨A,hA,hf⟩ := gridTargetBounds f
  obtain ⟨G,hG,hg⟩ := gridTargetBounds g₂
  obtain ⟨s,hs,hi⟩ := gridTargetIntegral f
  obtain ⟨g,hg₀,hi₂⟩ := gridTargetIntegral (fun i => g₂ i / 2)
  refine ⟨A,G,s,g,hA,hG,hs,hg₀,?_⟩
  intro F _ _ _ U Y v q B J D H hH hB hd hq hx hw hw' hb b z hb₀ hz₀ hqI hxI hwI hw'I hbI
  exact entry77JetTargetBudget v g₂ a q B J D hA hG hH hB hd hq
    (fun ψ j => hf ψ (.inl j)) (fun ψ j i => hf ψ (.inr (.inl (j,i))))
    (fun ψ j i => hf ψ (.inr (.inr (j,i)))) hg hx hw hw' hb b s g z hb₀ hs hg₀ hz₀ hqI
    (fun j => hi F (.inl j)) (fun j i => hi F (.inr (.inl (j,i))))
    (fun j i => hi F (.inr (.inr (j,i))))
    (fun i => by simpa only [map_div₀,map_ofNat] using hi₂ F i) hxI hwI hw'I hbI
#print axioms gridTargetUniform
end Q484.Katz
