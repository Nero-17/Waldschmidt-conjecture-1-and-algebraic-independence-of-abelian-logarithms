import Q484.HeightComplex.MarkedPhysicalGalois
import Q484.HeightFull.OrbitBaseJetProjective

namespace Q484.Height.MarkedProjection
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

variable {F : Type} [Field F]

theorem markedArchPoint {J : Type} {K : J → Type} (τ : F →+* ℂ)
    {A : ℝ} (hA : 0 ≤ A) (ok : Prop) (a : Values (F := F) K)
    (bounds : ok →
      ‖τ a.X‖ ≤ Real.exp A ∧
      (∀ i, ‖τ (a.B i)‖ ≤ Real.exp A) ∧
      (∀ i, ‖τ (a.W i)‖ ≤ Real.exp A) ∧
      (∀ i, ‖τ (a.W' i)‖ ≤ Real.exp A) ∧
      (∀ i j, ‖τ ((a.W i - a.U i j)⁻¹)‖ ≤ Real.exp A) ∧
      (∀ i j, ‖τ (a.Y i j)‖ ≤ Real.exp A) ∧
      (∀ i j, ‖τ ((a.Y i j)⁻¹)‖ ≤ Real.exp A)) :
    ∀ i, ‖τ (ratio (point ok a) i)‖ ≤ Real.exp A := by
  rintro ⟨t,j⟩
  by_cases h : ok
  · obtain ⟨hx,hb,hw,hw',hu,hy,hyi⟩ := bounds h
    rcases j with _|(_|⟨i,l⟩|⟨⟨i,j⟩,l⟩)
    · simpa [ratio,point,denom,h] using Real.one_le_exp hA
    · simpa [ratio,point,denom,h,coord] using hx
    · fin_cases l <;> simp [ratio,point,denom,h,coord,hb,hw,hw']
    · fin_cases l <;> simp only [ratio,point,denom,h,if_true,div_one,coord]
      · exact hu i j
      · exact hy i j
      · exact hyi i j
  · simp [ratio,point,denom,h,(Real.exp_pos A).le]

theorem markedArchScalar {N : ℕ} [NeZero N] (τ : F →+* ℂ)
    (r : ZMod N) {A : ℝ} (hA : 0 ≤ A) :
    ‖τ ((r.val : F) / N)‖ ≤ Real.exp A := by
  rw [map_div₀,map_natCast,map_natCast,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  refine le_trans ?_ (Real.one_le_exp hA)
  exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))).mpr
    (by exact_mod_cast (ZMod.val_lt r).le)

theorem markedArchRatio {L : Type} [Field L] [Algebra L F] [DecidableEq F]
    {I E B : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup B]
    {J : I → Type} {N d : ℕ} [NeZero N]
    (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (idx : Fin d ≃ Col I (PairIndex I))
    (W : WeierstrassCurve.Affine L) (base : E → I → B) (D : ∀ i, J i → B)
    (affine : B → Point (W.baseChange F))
    (vec : ZMod N → E → (Bool → Fin 2 → B) → I ⊕ (Bool × Fin 2) → F)
    (tor : ZMod N → E → (Bool → Fin 2 → B) → ∀ i, Labels J i → F)
    (τ : F →+* ℂ) {A : ℝ} (hA : 0 ≤ A) (row : Fin d → ZMod N) :
    let coords := gridPhysicalFamily W base D affine ZMod.val N vec tor
    let w := row ∘ idx.symm
    let z := orbitMarkedPoint Q basis w
    let Y := orbitPurePoint β w
    let a := coords (w .scalar) z Y
    (Good (base z) D → (∀ s i, Y s i ≠ 0) →
      (∀ i, ‖τ (a.B i)‖ ≤ Real.exp A) ∧
      (∀ i, ‖τ (a.W i)‖ ≤ Real.exp A) ∧
      (∀ i, ‖τ (a.W' i)‖ ≤ Real.exp A) ∧
      (∀ i j, ‖τ ((a.W i - a.U i j)⁻¹)‖ ≤ Real.exp A) ∧
      (∀ i j, ‖τ (a.Y i j)‖ ≤ Real.exp A) ∧
      (∀ i j, ‖τ ((a.Y i j)⁻¹)‖ ≤ Real.exp A)) →
    ∀ i, ‖τ (ratio (orbitProjectiveGrid Q basis β idx 1
      (projection base D coords) (Multiplicative.ofAdd row)) i)‖ ≤ Real.exp A := by
  intro coords w z Y a bounds
  unfold orbitProjectiveGrid
  dsimp only
  rw [one_smul]
  refine markedArchPoint τ hA (Good (combined (base z) Y) (marks D)) a ?_
  intro h
  obtain ⟨hg,hy⟩ := (combined_good _ _ _).mp h
  exact ⟨markedArchScalar τ (w .scalar) hA,bounds hg hy⟩

#print axioms markedArchRatio
end Q484.Height.MarkedProjection
