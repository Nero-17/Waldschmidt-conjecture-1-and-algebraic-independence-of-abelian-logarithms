import Q484.JointCrystal.Entry75ShortBaseChange
import Q484.Height.ComplexEmbedding
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (L : Type) [Field L] [CharZero L] [DecidableEq L] [Algebra K L] [Algebra L ℂ]
local notation "D" => (markedShort (W.c₄/12) (W.c₆/216))
local notation "B" => (W.baseChange L)
set_option quotPrecheck false
local notation "E" => ((W.baseChange L).baseChange ℂ)
local notation "S" => (((D).baseChange L).baseChange ℂ)

def entry75ShortComplexEquiv : (E).Point ≃+ (S).Point := by
  letI : (D).IsElliptic := entry75ShortElliptic W
  letI : (E).IsElliptic := ⟨by
    change IsUnit ((W.map (algebraMap K L)).map (algebraMap L ℂ)).Δ
    rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
    exact (W.isUnit_Δ.map _).map _⟩
  letI : (S).IsElliptic := ⟨by
    change IsUnit (((D).map (algebraMap K L)).map (algebraMap L ℂ)).Δ
    rw [WeierstrassCurve.map_Δ,WeierstrassCurve.map_Δ]
    exact ((D).isUnit_Δ.map _).map _⟩
  refine gridModelEquiv E S ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.Affine.baseChange,WeierstrassCurve.baseChange,
      WeierstrassCurve.map_c₄,WeierstrassCurve.map_c₆,markedShort,
      WeierstrassCurve.map,WeierstrassCurve.c₄,WeierstrassCurve.c₆,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
      map_zero,map_neg,map_add,map_sub,map_mul,map_div₀,map_ofNat,map_pow]
    <;> ring

theorem entry75ShortComplex_some (x y : ℂ) (h : (E).Nonsingular x y) :
    ∃ hn : (S).Nonsingular (x + (E).b₂ / 12) (y + ((E).a₁ * x + (E).a₃) / 2),
      entry75ShortComplexEquiv W L (.some x y h) = .some _ _ hn := ⟨_,rfl⟩

theorem entry75ShortComplex (P : (B).Point) :
    complexPointEmbedding D L (entry75ShortBaseChange W L P) =
    entry75ShortComplexEquiv W L (complexPointEmbedding W L P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    obtain ⟨hn,he⟩ := entry75ShortBaseChange_some W L x y h
    rw [he]
    have emb (U : WeierstrassCurve.Affine K) (a b : L) (ha : (U.baseChange L).Nonsingular a b) :
        ∃ hc : ((U.baseChange L).baseChange ℂ).Nonsingular (algebraMap L ℂ a) (algebraMap L ℂ b),
          complexPointEmbedding U L (.some a b ha) = .some _ _ hc := ⟨_,rfl⟩
    obtain ⟨_,h₁⟩ := emb D _ _ hn
    obtain ⟨hc,h₂⟩ := emb W x y h
    obtain ⟨_,h₃⟩ := entry75ShortComplex_some W L _ _ hc
    rw [h₁,h₂,h₃,Point.some.injEq]
    have hb : (E).b₂ = algebraMap L ℂ (B).b₂ := WeierstrassCurve.map_b₂ _ _
    simp only [hb,map_add,map_div₀,map_ofNat,map_mul]
    <;> exact ⟨trivial,rfl⟩

#print axioms entry75ShortComplex
end
end Q484.JointCrystal
