import ZilberPink.LiftBranchCompare
import ZilberPink.LiftBranchThreshold

/-!
# Continuing branch obstructions along a punctured holomorphic lift
-/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {d e r k p : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {u : DomainQuotient Γ D} {x : Vec d} {y : Vec e}
    {f : Vec d → DomainQuotient Γ D} {g : Vec e → DomainQuotient Γ D} {Z : Set (DomainQuotient Γ D)}

open ComplexGerms Resolution BranchMap

/-- Conditions imposed on a pair of branch centers during continuation. -/
structure BranchAgreement (Z : Set (DomainQuotient Γ D)) (p : ℕ)
    (f : Vec d → DomainQuotient Γ D) (x : Vec d) (g : Vec e → DomainQuotient Γ D) (y : Vec e) : Prop where
  eq : g y = f x
  first : BranchAnalytic f x
  second : BranchAnalytic g y
  full : BranchFull p f x
  left : ∀ᶠ t in 𝓝 x, f t ∈ Z
  right : ∀ᶠ t in 𝓝 y, g t ∈ Z

theorem badPairs_punctured {n : ℕ} {A : Vec n → Vec d} {B : Vec n → Vec e}
    {F : Ultrafilter (Vec n)} (hF : (F : Filter (Vec n)) ≤ generic 0)
    (hc : ∀ u : DomainQuotient Γ D, ∃ k, Nonempty (EmbeddingChart u k))
    (ha : AnalyticAt ℂ A 0) (hb : AnalyticAt ℂ B 0)
    (he : ∀ᶠ t in 𝓝[toric n] 0, BranchAgreement Z p f (A t) g (B t))
    (b : Vec n → ℕ)
    (ht : ∀ c j, Extends (fun t => threshold c (b t) (BranchOrder p j f (A t))))
    (hs : ∀ᶠ t in 𝓝[toric n] 0, ∀ c j, ZerosAt {v | threshold c (b v) (BranchOrder p j f (A v))} t)
    (hi : ∀ᶠ t in 𝓝[toric n] 0, ZerosAt {v | ¬ Regular Z (f (A v)) p} t)
    (hw : ∀ᶠ t in (F : Filter (Vec n)), BadPair p f (A t) g (B t)) :
    ∀ᶠ t in 𝓝[toric n] 0, ¬ Regular Z (f (A t)) p := by
  have hd : ∀ᶠ t in 𝓝[toric n] 0, BranchOrder p 0 f (A t) ∧ ∃ j, ¬ BranchOrder p j f (A t) := by
    filter_upwards [he] with t h
    obtain ⟨_,⟨L⟩⟩ := hc (f (A t))
    exact ⟨h.first.order_zero,BranchFull.finite_order h.full h.first L L.mem⟩
  obtain ⟨m,hm⟩ := order_at_generic hF b (fun j t => BranchOrder p j f (A t)) ht hs hd
  obtain ⟨U,hU,hc,hsub⟩ := punctured_preconnected hi
  have hh : ∀ᶠ t in (F : Filter (Vec n)), ∀ᶠ v in 𝓝 t, BranchAgreement Z p f (A v) g (B v) :=
    (eventually_nhds_of_generic (he.filter_mono generic_le_toric)).filter_mono hF
  have h₁ : ∀ᶠ t in (F : Filter (Vec n)), t ∈ U := hF (generic_le_toric hU)
  have h₂ := (ha.prod hb).eventually_analyticAt.filter_mono (hF.trans generic_le_nhds)
  obtain ⟨t,hU',hab,h,hbad,hyes,hno,hl⟩ := (h₁.and (h₂.and (hh.and (hw.and hm)))).exists
  have h' := h.self_of_nhds
  have hn := hbad.near h'.eq h'.first h'.second hyes hno
  have hirr : ∀ᶠ v in 𝓝 t, ¬ Regular Z (f (A v)) p := by
    filter_upwards [hab.continuousAt.eventually hn,h,hl] with v hn hv hl
    exact (hn hv.eq hv.full hl).not_regular hv.eq hv.first.1 hv.second.1 hv.left hv.right
  exact mem_of_superset hU ((AttachedChart.propagate hc (fun _ ht => hsub ht) hU' hirr).trans interior_subset)

end ZilberPink.Coordinates.DomainQuotient
