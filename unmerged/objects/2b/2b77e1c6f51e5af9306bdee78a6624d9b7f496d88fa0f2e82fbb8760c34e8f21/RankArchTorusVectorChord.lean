import Q484.HeightFull.MarkedArchSigma
namespace Q484.Height
open Q484.HeightFull Q484.HeightGrid
attribute [local instance] MarkedArchSigmaData.group
variable {G A F V : Type} [AddCommGroup G] [AddCommGroup A] [Field F] [AddCommGroup V]
    {f : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {lg : A → ℂ}

theorem rankArchTorusVectorChord (d : MarkedArchSigmaData f g₂ x y S lg)
    (π : G →+ A) (R a : G)
    (expV : ℂ × ℂ →+ V) (i : ℂ →+ V) (sec : d.C → V)
    (chart : ∀ z b, d.proj z ≠ 0 → expV (z,b + d.ζ z) = sec (d.proj z) + i b)
    (ha : π a ≠ 0) (hr : π R ≠ 0) (hra : π (R+a) ≠ 0) :
    sec (d.emb (π a)) + sec (d.emb (π R)) = sec (d.emb (π (a+R))) -
      i (coverSlope d.X d.Y (lg (π a)) (lg (π R))) := by
  have nz (z : ℂ) (hz : S z ≠ 0) : d.proj z ≠ 0 := by
    intro h
    obtain ⟨j,hj⟩ := (d.exactness z).mp h
    obtain ⟨k,_,hk⟩ := d.periods.shift j
    exact hz (by simpa [hj,d.periods.zero] using hk 0)
  have h0 (u : A) (hu : u ≠ 0) :
      sec (d.emb u) = expV (lg u,d.ζ (lg u)) := by
    simpa only [zero_add,map_zero,add_zero,d.law] using
      (chart (lg u) 0 (nz _ (d.nz u _ (d.law u) hu))).symm
  have hs : d.proj (lg (π a) + lg (π R)) = d.emb (π (a+R)) := by
    rw [map_add,d.law,d.law,map_add π,map_add d.emb]
  have hn := d.nz _ _ hs (by rwa [add_comm a R])
  rw [h0 _ ha,h0 _ hr,← map_add expV,
    coverSlope_eq d.disc d.periods.simple _ _ (d.nz _ _ (d.law _) ha)
      (d.nz _ _ (d.law _) hr) hn]
  have h := chart _ (-(d.ζ (lg (π a) + lg (π R)) - d.ζ (lg (π a)) - d.ζ (lg (π R))))
    (nz _ hn)
  rw [hs,map_neg,show -(d.ζ (lg (π a) + lg (π R)) - d.ζ (lg (π a)) - d.ζ (lg (π R))) +
    d.ζ (lg (π a) + lg (π R)) = d.ζ (lg (π a)) + d.ζ (lg (π R)) by ring] at h
  simpa only [sub_eq_add_neg] using h
#print axioms rankArchTorusVectorChord
end Q484.Height

