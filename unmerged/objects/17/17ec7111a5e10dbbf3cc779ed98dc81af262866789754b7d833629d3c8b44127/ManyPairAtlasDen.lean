import Q484.JointCrystal.ManyPairAtlasLetterDen
import Q484.JointCrystal.ManyPairAtlasCorr
namespace Q484.JointCrystal
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.CompareFull Q484.Mixed Q484.Local Q484.Arch Q484.Readout
open Q484.Tensor Q484.Criterion MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 12000
set_option maxRecDepth 8192
variable {k d N : ℕ} [NeZero N] {β G K Vars Place : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

local notation "Rows" => (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))
local notation "X₀" => (JetIndex d J₀ × G)

theorem manyPairAtlasDen
    (poly : Place → BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial Vars K)
    (π : Place → Equiv.Perm X₀) (mask : Place → BoundedFrequency d m → Finset X₀)
    (corr : Matrix X₀ X₀ K) (lift : Place → BoundedFrequency d m → Matrix X₀ X₀ K)
    {D : Ideal (𝓞 K)} (hd : D ≠ ⊥) {price : ℝ} (hprice : normalizedLogNorm D ≤ price)
    (hpoly : ∀ v u y t, (∑ i,t i) ≤ J₀ → gridIdealClear D (poly v u y t))
    (R : ℝ) (hr : 0 < R) (ht : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card X₀:ℝ)*(2*(0:ℝ)))
    (p e : ℕ) (hp : 0 < p)
    (hlift : ∀ v u i j, ∃ t : 𝓞 K, ((p^(2*e):ℕ):K) * lift v u i j = algebraMap (𝓞 K) K t)
    {c : ℕ} (hc : 0 < c) (hw : ∀ i, clearsGrid c (w i)) (hroot : ζ ^ N = 1) :
    let repl := fun v u => eraseRows (mask v u) (waveShear (π v) (productJet J₀ (poly v u))) *
      (waveShear (π v) corr).map (MvPolynomial.C : K →+* MvPolynomial Vars K) + (lift v u).map MvPolynomial.C

    let T := J + full.card * (m-1)
    let n := Fintype.card (Fin k × β → G) * c ^ T * T.factorial
    ∃ den : Ideal (𝓞 K),
    den ≠ ⊥ ∧ normalizedLogNorm den ≤
      price + 2 * e * Real.log p + Real.log (n:ℝ) ∧
    ∀ (v : Place) (l : SingleAlphabet (Fin k × β) d m) (i j : Rows), gridIdealClear den (modelReplacement P full m J J₀ (fun _ => repl v) w χ ζ q l i j) := by
  have heq := manyPairAtlasCorr corr hr ht
  have hcorr (i j : X₀) : IdealClears (1 : Ideal (𝓞 K)) (corr i j) := by
    rw [heq,Matrix.one_apply]
    split
    · exact fun x _ => ⟨x,mul_one _⟩
    · exact fun _ _ => ⟨0,by simp⟩
  let L := Ideal.span {(↑(p^(2*e) : ℕ) : 𝓞 K)}
  have hl : L ≠ ⊥ := natCast_span_ne_bot (pow_pos hp _)
  have clear (v : Place) (u : BoundedFrequency d m) (i j : X₀) : IdealClears L (lift v u i j) := by
    apply idealClears_natCast
    obtain ⟨t,ht⟩ := hlift v u i j
    rw [ht]
    exact t.property
  intro repl T n
  obtain ⟨nz,cost,good⟩ := manyPairAtlasLetterDen P full m J J₀ w χ ζ q poly π mask corr lift
    hd one_ne_zero hl hpoly hcorr clear hc hw hroot
  refine ⟨_,nz,cost.le.trans ?_,good⟩
  have h1 : normalizedLogNorm (1 : Ideal (𝓞 K)) = 0 := by simp [normalizedLogNorm]
  unfold L
  rw [h1,add_zero,normalizedLogNorm_natCast,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add (add_le_add hprice le_rfl) le_rfl

#print axioms manyPairAtlasDen
end Q484.JointCrystal


