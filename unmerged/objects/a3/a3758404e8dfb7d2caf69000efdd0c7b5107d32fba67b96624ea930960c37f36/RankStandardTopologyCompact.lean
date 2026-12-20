import Q484.HeightFull.RankAnalyticLift
namespace Q484.Height
open Filter Topology WeierstrassCurve.Affine
open scoped Classical

private theorem rankConeCompact {G F : Type} [NormedField F] [ProperSpace F]
    (X Y Z : G → F) (H : F × F × F → F) (c : Continuous H)
    (nonzero : ∀ a, Y a ≠ 0 ∨ Z a ≠ 0)
    (he : ∀ a (t : F), H (t * X a,t * Y a,t * Z a) = 0)
    (hs : ∀ x y z, H (x,y,z) = 0 → ‖(x,y,z)‖ = 1 →
      ∃ a : G × Fˣ, ((a.2 : F) * X a.1, (a.2 : F) * Y a.1, (a.2 : F) * Z a.1) = (x,y,z)) :
    @CompactSpace G (rankConeTopology X Y Z) := by
  let S := Metric.sphere (0 : F × F × F) 1 ∩ {v | H v = 0}
  have hc : IsCompact S := (isCompact_sphere _ _).inter_right (isClosed_eq c continuous_const)
  let v := fun a : G × Fˣ =>
    ((a.2 : F) * X a.1, (a.2 : F) * Y a.1, (a.2 : F) * Z a.1)
  letI : TopologicalSpace (G × Fˣ) := TopologicalSpace.induced v inferInstance
  letI : TopologicalSpace G := rankConeTopology X Y Z
  have hp : Continuous (Prod.fst : G × Fˣ → G) := continuous_coinduced_rng
  have cc : IsCompact (v ⁻¹' S) := by
    have hind : Topology.IsInducing v := ⟨rfl⟩
    rw [hind.isCompact_iff]
    rw [Set.image_preimage_eq_of_subset]
    · exact hc
    · rintro ⟨x,y,z⟩ ⟨h1,h2⟩
      exact hs x y z h2 (by simpa [Metric.mem_sphere] using h1)
  have eq : Prod.fst '' (v ⁻¹' S) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    have nz : (X a,Y a,Z a) ≠ (0 : F × F × F) := by
      intro h
      rcases nonzero a with hy|hz
      · exact hy (congrArg (fun u => u.2.1) h)
      · exact hz (congrArg (fun u => u.2.2) h)
    obtain ⟨k,hk⟩ : ∃ k : F, ‖k‖ = ‖(X a,Y a,Z a)‖ := by
      rw [Prod.norm_def,Prod.norm_def]
      rcases max_choice ‖X a‖ (max ‖Y a‖ ‖Z a‖) with hx|hx
      · exact ⟨_,hx.symm⟩
      · rw [hx]
        rcases max_choice ‖Y a‖ ‖Z a‖ with hy|hz
        · exact ⟨_,hy.symm⟩
        · exact ⟨_,hz.symm⟩
    have nk : k ≠ 0 := norm_pos_iff.mp (hk.symm ▸ norm_pos_iff.mpr nz)
    refine ⟨(a,Units.mk0 k⁻¹ (inv_ne_zero nk)),⟨?_,he a k⁻¹⟩,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right]
    change ‖k⁻¹ • (X a,Y a,Z a)‖ = 1
    rw [norm_smul,norm_inv,← hk,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nk)]
  exact ⟨eq ▸ cc.image hp⟩

local instance rankStandardCompactPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

theorem rankStandardTopologyCompact (W : WeierstrassCurve.Affine ℤ) (q : Nat.Primes)
    (hW : W.Δ ≠ 0) :
    @CompactSpace (bernardiFibre W q) (rankProjectiveTopology W q) := by
  let E := W.map (Int.castRingHom ℚ_[q.val])
  haveI : E.IsElliptic := by
    constructor
    simp only [E, WeierstrassCurve.Affine.map, WeierstrassCurve.map_Δ, Int.coe_castRingHom,
      isUnit_iff_ne_zero]
    exact_mod_cast hW
  let H := fun v : ℚ_[q.val] × ℚ_[q.val] × ℚ_[q.val] =>
    v.2.1^2*v.2.2 + E.a₁*v.1*v.2.1*v.2.2 + E.a₃*v.2.1*v.2.2^2 -
      (v.1^3 + E.a₂*v.1^2*v.2.2 + E.a₄*v.1*v.2.2^2 + E.a₆*v.2.2^3)
  refine rankConeCompact (bernardiActualX W q.val)
    (fun A => if A = 0 then 1 else bernardiActualY W q.val A)
    (fun A => if A = 0 then 0 else 1) H (by unfold H; fun_prop) ?_ ?_ ?_
  · intro a
    by_cases e : a = 0 <;> simp [e]
  · intro a t
    cases a with
    | zero => simp [H, show (Point.zero : bernardiFibre W q) = 0 from rfl, show bernardiActualX W q.val 0 = 0 from rfl]
    | some x y h =>
      have hn : Point.some x y h ≠ 0 := fun e => by cases e
      simp only [if_neg hn, bernardiActualX, bernardiActualY, H]
      have eq : E.Equation x y := h.1
      rw [equation_iff] at eq
      linear_combination t^3 * eq
  · intro x y z eq norm
    change y^2*z + E.a₁*x*y*z + E.a₃*y*z^2 -
      (x^3 + E.a₂*x^2*z + E.a₄*x*z^2 + E.a₆*z^3) = 0 at eq
    by_cases nz : z = 0
    · subst z
      have hx : x = 0 := by simpa using eq
      subst x
      have hy : y ≠ 0 := by
        intro he
        subst y
        simp [Prod.norm_def] at norm
      refine ⟨(0,Units.mk0 y hy), ?_⟩
      simp [show bernardiActualX W q.val 0 = 0 from rfl]
    have ea : E.Equation (x/z) (y/z) := by
      rw [equation_iff]
      field_simp
      linear_combination eq
    have p := E.equation_iff_nonsingular.mp ea
    have hn : Point.some _ _ p ≠ 0 := fun e => by cases e
    refine ⟨(Point.some _ _ p,Units.mk0 z nz),?_⟩
    simp only [if_neg hn,bernardiActualX,bernardiActualY,Units.val_mk0, mul_one]
    simp [mul_div_cancel₀ _ nz]

#print axioms rankStandardTopologyCompact
end Q484.Height


