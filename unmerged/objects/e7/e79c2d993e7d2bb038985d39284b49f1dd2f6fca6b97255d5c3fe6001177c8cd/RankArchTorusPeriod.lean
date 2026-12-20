import Q484.HeightFull.RankArchTorusPeriodBounds
import Q484.HeightFull.RankArchTorusLong
import Q484.HeightComplex.RankRayData
import Q484.HeightComplex.PoleTorAllChord
import Q484.HeightFull.RankArchTorusValues
namespace Q484.Height
open Q484.HeightFull MarkedProjection MarkedUnit Q484.HeightDisk
open Q484.HeightComplex Q484.HeightGrid PowerSeries NormedSpace
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
variable {B A F T L G : Type} [AddCommGroup B] [AddCommGroup A]
  [NormedField F] [CharZero F] [AddCommGroup T] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G]

attribute [local instance] MarkedArchSigmaData.group
theorem rankArchTorusPeriod (D : SigmaExtension A F) (φ : B →+ A) (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (ψ : T →+ D.Point (φ b))
    (proj : ∀ y, (ψ y).base = φ (p y))
    (ker : ∀ a, ψ (κ.symm a).val = ⟨0,a⟩)
    (lift : G →+ T) (good : G → Prop) (R : G)
    (sec : ∀ g, good g ∨ g = R →
      ψ (S (p (lift g))) = D.zeroSection (φ b) (φ (p (lift g))))
    {f : F →+* ℂ} {g₂ : F} {x y : A → F} {S₀ : ℂ → ℂ} {lg : A → ℂ}
    (d : MarkedArchSigmaData f g₂ x y S₀ lg)
    (realize : ∀ a b c, f ((D.μ a b c).toMul : F) = sigmaMultiply S₀ (lg a) (lg b) (lg c))
    (σ : F →+* L) (mark : φ b ≠ 0) (nz : ∀ a, good a → φ (p (lift a)) ≠ 0)
    (away : ∀ a, good a → φ (p (lift a)) + φ b ≠ 0)
    (r u : Subtype good → ℂ) (β : G → F)
    (pr : ∀ a, d.proj (r a) = d.emb (φ (p (lift a.val))))
    (coord : ∀ a : Subtype good, f (β a.val) = u a - d.ζ (r a))
    (add : ∀ a c (ha : good a) (hc : good c) (hac : good (a+c)), ∃ w,
      r ⟨a+c,hac⟩ = r ⟨a,ha⟩ + r ⟨c,hc⟩ + d.Λ w ∧
      u ⟨a+c,hac⟩ = u ⟨a,ha⟩ + u ⟨c,hc⟩ + d.quasi w)
    (Λ : PeriodPair) (ex : d.X = Λ.weierstrassP) (ey : d.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, S₀ w = 0)
    (dz : ∀ w, S₀ w ≠ 0 → HasDerivAt d.ζ (-Λ.weierstrassP w) w)
    (g₃ : F) (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (E : WeierstrassCurve L) (W Z : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*Z) = PowerSeries.subst (X*Z) (longField E W))
    (hg₂ : σ g₂ = E.c₄/12) (hg₃ : σ g₃ = E.c₆/216)
    (bx : ∀ a, good a → ‖σ (x (φ (p (lift a))))‖ ≤ (prime:ℝ)^2)
    (by₀ : ∀ a, good a → ‖σ (y (φ (p (lift a))))‖ ≤ (prime:ℝ)^2)
    (bb : ∀ a, good a → ‖σ (β a)‖ ≤ (prime:ℝ)^2)
    (a : G) (ha : good a) (hra : good (R+a))
    {X₀ Y₀ B₀ : ℕ → L} {z t q : L} (jet : HJet X₀ Y₀ B₀ (σ g₂))
    (xa : X₀ 0 = σ (x (φ (p (lift a))))) (ya : Y₀ 0 = σ (y (φ (p (lift a)))))
    (ba : B₀ 0 = σ (β a))
    (xr : jetShift X₀ z 0 = σ (x (φ (p (lift (R+a))))))
    (yr : jetShift Y₀ z 0 = σ (y (φ (p (lift (R+a))))))
    (br : jetShiftB B₀ z t 0 = σ (β (R+a)))

    (hz : ‖z‖ ≤ ((prime:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((prime:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((prime:ℝ)^6)⁻¹)
    (nz₀ : z ≠ 0) (nq : q ≠ 0) (s : F) (v : L) :
    let M := longX W⁻¹ Z E.b₂
    let V := fun i => hValue (initialH M (σ (x (φ (p (lift i))))) (σ (y (φ (p (lift i)))))
        (σ (β i)) (σ g₂)) q
    let m := -(hValue (zetaSeries M) z/z+hValue (zetaSeries M) q/q+jetShiftB B₀ (z+q) 0 0-B₀ 0)
    let w := σ s * ((z+q)*hValue (sigmaSeries M) (z+q)) /
        (z*hValue (sigmaSeries M) z*(q*hValue (sigmaSeries M) q))*NormedSpace.exp (-t*q)
    ∀ (hs₀ : σ s ≠ 0) (scale : σ s = q*hValue (sSeries M) q)
    (mu : σ ((D.μ (φ (p (lift R))) (φ (p (lift a))) (φ b)).toMul : F) = (-m)⁻¹)
    (hxq : σ (x (φ b)) = hValue M q / q^2)
    (hyq : σ (y (φ b)) = (-2) * hValue (ySeries M) q / q^3)
    (hne : ∀ i, good i → σ (x (φ (p (lift i)))) ≠ hValue M q / q^2)
    (base : σ (s * (markedCoordinate p κ S hs (lift R) : F)) / w = v),
    let ρ := fun u => s * (markedCoordinate p κ S hs (lift u) : F)
    (∀ u, good u → σ (ρ u) / V u ≠ 0) ∧
    (∀ u t, good u → good t → good (u+t) →
      σ (ρ (u+t)) / V (u+t) = σ (ρ u) / V u * (σ (ρ t) / V t)) ∧
    ∃ u, good u ∧ σ (ρ (R+u)) / V (R+u) = v * (σ (ρ u) / V u) := by
  intro M V m w hs₀ scale mu hxq hyq hne base
  have hg := rankArchTorusPeriodBounds prime E h1 h2 h3 h4 h6 (σ g₂) hg₂
  have disc := d.disc
  rw [ex,ey] at disc
  let P := fun i : Subtype good => φ (p (lift i.val))
  have initial := receive_H_period (I := Subtype good) prime f σ g₂ g₃ Λ disc d.periods.simple
    zero dz hf₂ hf₃ E W Z h1 h2 h3 h4 h6 hw hflow
    (fun i => x (P i)) (fun i => y (P i)) (fun i => β i.val) q
    (fun i => bx _ i.property) (fun i => by₀ _ i.property) (fun i => bb _ i.property)
    hg₂ hg₃ hq nq r u (fun i => d.nz _ _ (pr i) (nz _ i.property))
    (fun i => (d.hp _ _ (pr i) (nz _ i.property)).trans (congrFun ex _))
    (fun i => (d.hy _ _ (pr i) (nz _ i.property)).trans (congrFun ey _)) coord
  apply initial.elim
  intro A₀ initA
  have hf := initA.1
  have hσ := initA.2.1
  have law := initA.2.2.2
  have hf₀ : ShortSeries (PowerSeries.map f A₀) (fun q => q^2 * Λ.weierstrassP q) := by
    rw [hf]
    exact shortLaurent_series disc ((short_sigma_near disc).mono dz)
  have chord := hpTorAllChord d D realize σ φ p lift b good mark nz away r u
    (fun i => β i.val) pr coord add Λ ex ey zero dz A₀ hf₀ hf₂ prime bx _ _ hxq hyq hne
  have ray := rankRayData d σ _ (nz a ha) _ _ (pr ⟨a,ha⟩) (β a) (coord ⟨a,ha⟩)
    Λ ex ey zero dz A₀ hf₀ hf₂ M hσ jet xa.symm ya.symm ba.symm z q
  have hp1 : 1 ≤ (prime:ℝ) := by exact_mod_cast hp.out.one_le
  have hx : ‖X₀ 0‖ ≤ (prime:ℝ)^3 := by rw [xa]; exact (bx a ha).trans (pow_le_pow_right₀ hp1 (by decide))
  have hy : ‖Y₀ 0‖ ≤ ((prime:ℝ)^3)^2 := by
    rw [ya,← pow_mul]; exact (by₀ a ha).trans (pow_le_pow_right₀ hp1 (by decide))
  have hb : ‖B₀ 0‖ ≤ (prime:ℝ)^3 := by rw [ba]; exact (bb a ha).trans (pow_le_pow_right₀ hp1 (by decide))
  have pair :=  rankArchTorusPair prime _ _ _ _ _ _ M (σ g₂) z t q jet hx hy hb hg hz ht xa ya ba xr yr br
  have va := pair.1
  have vra := pair.2
  obtain ⟨hA,haW,hZ,ha₁,ht₁,hb₂,_⟩ := modelCoefficients prime E W Z h1 h2 h3 h4 h6 hw hflow
  dsimp only [P] at law
  unfold M at scale
  rw [← scale] at law
  exact rankArchTorusLong D φ b p κ S hs ψ proj ker lift good R sec f σ
    (fun i => initialH A₀ (x (P i)) (y (P i)) (β i.val) g₂) (sSeries A₀) A₀ (C (-2)*ySeries A₀) V s
    (hValue M q / q^2) ((-2)*hValue (ySeries M) q / q^3) prime
    law chord a ha hra jet hx hy hb hg W⁻¹ Z E.a₁ E.b₂ hA haW hZ ha₁ ht₁ hb₂ hz ht hq nz₀ nq v
    hs₀ scale mu ray va vra base
#print axioms rankArchTorusPeriod
end Q484.Height
