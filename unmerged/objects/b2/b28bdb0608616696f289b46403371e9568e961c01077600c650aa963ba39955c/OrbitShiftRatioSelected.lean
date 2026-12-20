import Q484.HeightFull.OrbitShiftPureRatio
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
open MarkedProjection
variable {K : Type} [NormedField K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic] (emb : B →+ W.Point)
  {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, M i → B)

open Real Q484.HeightFull
theorem orbitShiftRatioSelected (sample : Finset Rows) (x : Rows) (c : ℕ)
    (bound : (sample.filter fun y => x+y ∈ orbitShiftLocalBad e Q basis β p t W emb
      (orbitDeleted D)).card ≤ c)
    {F : Type} [Field F] (a : Rows → Values (F:=F) M)
    (v : F → ℝ) (hv₀ : v 0 = 0) (hv₁ : v 1 = 1)
    (C m H : ℝ) (hm : 0 ≤ m) (hH : 0 ≤ H)
    (budget : C + m * (((Fintype.card J : ℝ) + 2 * ∑ i, (Fintype.card (M i) : ℝ)) *
        log ‖(N : K)‖⁻¹) ≤ H)
    (data : ∀ z, orbitShiftPureGood e Q basis β p t W emb D z →
             let R := orbitShiftActual e Q basis β p t z
             let f := fun x : B => log (max 1 ‖affineCoords W (emb x) false‖) / 2
             (∀ i j, log (max 1 (max (v ((a z).Y i j)) (v (((a z).Y i j)⁻¹)))) ≤
               C + m * ((∑ k, f (R k)) + (∑ k, ∑ r,
                  (f (R (.inl k) - D k r) + f (R (.inl k) + D k r))))) ∧
             v (a z).X ≤ exp H ∧ (∀ i, v ((a z).B i) ≤ exp H) ∧
             (∀ i, v ((a z).W i) ≤ exp H) ∧ (∀ i, v ((a z).W' i) ≤ exp H) ∧
             (∀ i j, v (((a z).W i - (a z).U i j)⁻¹) ≤ exp H)) :
    (sample.filter fun y => ∃ j : Unit × P M,
      exp H < v (point True (a (x+y)) j.1 j.2 /
        point True (a (x+y)) j.1 (denom M j.1))).card ≤ c := by
  refine le_trans (card_le_card ?_) (orbitShiftPureSelected e Q basis β p t W emb D sample x c bound)
  intro y hy
  obtain ⟨hy,j,hj⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hy,fun good => ?_⟩
  obtain ⟨hu,hx,hb,hw,hw',hi⟩ := data _ good
  exact hj.not_ge (orbitShiftPureRatio e Q basis β p t W emb D (a (x+y)) v hv₀ hv₁
    (x+y) good C m H hm hH budget hu hx hb hw hw' hi j)
#print axioms orbitShiftRatioSelected
end
end Q484.Height
