import Q484.SignedFull.SingleTowerLiftFamily83
import Q484.SignedFull.DirectPsiWindowSingle
import Q484.HeightFull.ChosenTowerLocal
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem singleTowerPlace83 {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ r in atTop,
    let recv := (m r:ℝ)*smoothR (m r)^(a+200)
    let P₀ := precision α (m r) (Δ r)
    ∀ {I F Base : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F))),
    ∀ {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (τ : receiveField F p place v →+* K)
    (hτ : ∀ a, ‖τ a‖ = ‖a‖),
    let σ := τ.comp (algebraMap F (receiveField F p place v))
    ∀ (E₀ : WeierstrassCurve ℚ) (W₁ T₁ : PowerSeries ℚ)
    (h1 : IsIntegral ℤ E₀.a₁) (h2 : IsIntegral ℤ E₀.a₂) (h3 : IsIntegral ℤ E₀.a₃)
    (h4 : IsIntegral ℤ E₀.a₄) (h6 : IsIntegral ℤ E₀.a₆) (hw : LongWEquation E₀ W₁)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField E₀ W₁)),
    let series := PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W₁⁻¹ T₁ E₀.b₂))
    let g := algebraMap ℚ F (E₀.c₄/12)
    ∀ {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (hN : ¬ p ∣ N) {B : Type} [AddCommGroup B]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coords : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ)),
    let root := fun a => ((roots a).val.toMul : F)
    ∀ (hroot : ∀ t, root t ^ N = 1)
    (hcoord : ∀ P : B, N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coords P r))
    (n : ℕ) (z₀ : MarkParam I (PairIndex I) → receiveField F p place v), let z := τ ∘ z₀
    ∀ (c t : I → F)
    [Nonempty (MarkParam I (PairIndex I))] {L : PsiAxis I → Type} (axis : Sigma L ≃ (PairIndex I))
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (depth : ℕ) (hdepth : 39 ≤ depth)
    (hleft : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^depth)⁻¹)
    (hsmall : ∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^25)⁻¹)
    {A : Type} (pol : A → MvPolynomial (Unit × P L) F)
    (D J₀ bits : ℕ) (hzright : ∀ i, ‖z (.inr i)‖ ≤ 1)
    (φ₀ : F →+* ℂ) (ii : F) (hii : φ₀ ii = Complex.I)
    (G : ℝ) (hG : 0 ≤ G) (hdeg : ∀ a, (pol a).totalDegree ≤ D)
    (hdy : ∀ a j, ∃ x y : ℤ, (2:F)^bits * (pol a).coeff j = (x:F)+(y:F)*ii)
    (hD : (D:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hj' : (J₀:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hprice : G+bits*Real.log 2 ≤ m r*smoothR (m r)^(a+7)),
    ∀ (ok : (Fin d → ZMod N) → Prop)
    (except : A → Finset (Multiplicative (Fin d → ZMod N)))
    (good : ∀ idx y₀, y₀ ∉ except idx → ok y₀.toAdd)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → PairIndex I → Bool → F),
    chosenTowerLocal p e lab coords roots σ n z g series c t ok values tor →
    let E := fun _ : I => E₀
    let S := fun _ : I => series
    let g₂ := fun _ : PsiAxis I => g
    let β := fun _ : PsiAxis I => lab
    let coord := fun _ : PsiAxis I => coords
    ∃ shift : Equiv.Perm (Multiplicative (Fin d → ZMod N)),
    (∃ (rr : I → ZMod N × ZMod N) (cc : PairIndex I → ZMod N)
       (ff : (I → ZMod N × ZMod N) → PairIndex I → ZMod N),
       (∀ a b, ff (a+b) = ff a + ff b) ∧ shift = rankArchShift e rr cc (fun _ a _ => ff a)) ∧
    (∀ {d₁ : ℕ} (single : Fin d₁ ≃ SingleCol I (PairIndex I)),
      let π := single.symm ∘ collapseCol ∘ e
      let lift := fun y : Multiplicative (Fin d₁ → ZMod N) => Multiplicative.ofAdd (y.toAdd ∘ π)
      ∃ perm : Equiv.Perm (Multiplicative (Fin d₁ → ZMod N)),
        (∀ y, lift (perm y) = shift (lift y)) ∧
        ∀ y, lift (perm.symm y) = shift.symm (lift y)) ∧
    (∃ T₀ : CoordinateAut (Col I (PairIndex I)) N, shift = orbitGridPerm e T₀) ∧
    ∀ idx y₀, y₀ ∉ except idx →
    let w := shift y₀
    let x := chosenGeneratorPoint e lab coords root w
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let u := values y₀.toAdd
    ∀ (k : Fin d → ℕ), (∑ i, k i) ≤ J₀ →
    let f := pol idx
    let gen := rawPsiCoord (chosenGeneratorPoint e lab coords root y₀) n g c t row col e u
      (tor y₀.toAdd) axis
    let xx := fun z : Fin d → ZMod N => chosenGeneratorPoint e lab coords root (Multiplicative.ofAdd z)
    let T := psiChartSeries g n row col series axis f
    let W := chosenGeneratorField (I:=I) (J:=PairIndex I) (n:F) g
    let poly := fun z => jetCut ((chosenPsiSeries e row col W (xx z) (chosenTotalTerms T)
      (chosenTotalCoeff T) chosenTotalIndex k).layer c) ⌈41*P₀⌉₊
    ‖σ (Q484.Local.letterCoeff f gen k) - eval (τ ∘ z₀) (MvPolynomial.map σ (poly w.toAdd))‖ ≤
      (2:ℝ)^(-40*P₀) ∧ ‖σ (Q484.Local.letterCoeff f gen k)‖ ≤ (2:ℝ)^recv := by
  filter_upwards [singleTowerLiftFamily83 scale a hα p] with r core
  intro recv P₀ I F Base _ _ _ _ _ _ _ place _ _ v K _ _ _ _ _ τ hτ σ E₀ W₁ T₁ h1 h2 h3 h4 h6 hw hflow series g
  intro d _ _ N _ hN B _ e lab coords roots root hroot hcoord n z₀ z c t _ L axis hc depth hdepth hleft₀ hsmall
  intro A pol D J₀ bits hzright φ₀ ii hii G hG hdeg hdy hD hj hprice ok except good values tor geom
  refine geom _ ?_
  intro G₀ _ gamma hg R Q hQ basis H _ proj ι ht hinj hcard hR rho valH laws axlaw invariant rr hq hgamma nz htor hgeom
  obtain ⟨shift,explicitShift,commute,hshift,hscalar,hrow,hs⟩ := core (I:=I) place v τ hτ (fun _ => E₀) (fun _ => W₁) (fun _ => T₁)
    (fun _ => h1) (fun _ => h2) (fun _ => h3) (fun _ => h4) (fun _ => h6) (fun _ => hw) (fun _ => hflow)
    (fun _ => E₀.c₄/12) (fun _ => E₀) (fun _ => h1) (fun _ => h2) (fun _ => h3) (fun _ => h4) (fun _ => h6)
    (fun _ => rfl) (fun _ => rfl) hN (B₀:=fun _ => B) e (fun _ => lab) (fun _ => coords) roots hroot (fun _ => hcoord)
    n (n:ℚ) (map_natCast _ _) z₀ c t axis hc depth hdepth hleft₀ hsmall pol D J₀ bits hzright φ₀ ii hii G hG
    hdeg hdy hD hj hprice gamma hg R Q hQ basis proj ι ht hinj hcard hR rho valH laws axlaw invariant rr hq hgamma ok except good nz
  refine ⟨shift,⟨rr,explicitShift⟩,commute,hshift,?_⟩
  refine @fun idx y₀ hy k hk => ?_
  obtain ⟨y,X₀,Y₀,b,Ds,jet,hz,hstart,hend,hu,hmap,bounds,hv,chord⟩ :=
    hgeom shift hscalar hrow y₀ (good idx y₀ hy)
  have h := hs idx y₀ hy y (values y₀.toAdd) X₀ Y₀ b jet hz hstart hend hu Ds hmap bounds hv chord k hk
  have he : tor y₀.toAdd = fun j (s : Bool) => if s then rho j (orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm))
        else (rho j (orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)))⁻¹ := funext fun j => funext (htor _ j)
  have hp : chosenManyGeneratorPoint (B₀:=fun _ => B) e (fun _ => lab) (fun _ => coords) root =
      chosenGeneratorPoint e lab coords root := by
    funext y j
    exact chosenManyGeneratorPoint_eq e (fun _ => lab) (fun _ => coords) root y j
  dsimp only at h
  simp only [map_natCast,hp,rawPsiSingleCoord] at h
  rw [he]
  exact h
#print axioms singleTowerPlace83
end Q484.Signed.Direct

