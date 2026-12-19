import ZilberPink.ResolutionFace

/-!
# Simultaneous equations with an excluded analytic subgerm
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section


variable {n : ℕ} {x : Vec n} {F : Ultrafilter (Vec n)}

theorem Simple.zero_of_ultra {k : ℕ} {g : Vec k → Vec n} {f : Vec n → ℂ}
    (h : Simple (f ∘ g)) (hl : (F : Filter (Vec n)) ≤ map g (𝓝[toric k] 0))
    (hz : ∀ᶠ y in (F : Filter (Vec n)), f y = 0) :
    ∀ᶠ y in 𝓝 0, f (g y) = 0 := by
  rcases h with h|⟨a,h⟩
  · exact h
  have hh : ∀ᶠ y in (F : Filter (Vec n)), f y ≠ 0 := by
    apply hl
    change ∀ᶠ t in 𝓝[toric k] 0, f (g t) ≠ 0
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds h.near_ne] with t ht he
    exact he.mpr fun i _ => ht i
  obtain ⟨_,he,hn⟩ := (hz.and hh).exists
  exact (hn he).elim

private theorem exclude {ι : Type} [Finite ι] (b : ι → Vec n → ℂ)
    (hs : ∀ i, Simple (b i)) (hd : ∀ i j, Simple (fun t => b i t - b j t))
    (hn : ∃ᶠ t in 𝓝 0, ∃ i, b i t ≠ 0) :
    ∃ a : Ex n, ∀ᶠ t in 𝓝 0, (∃ i, b i t ≠ 0) ↔ ∀ j, a j ≠ 0 → t j ≠ 0 := by
  classical
  let J := {i : ι // Normal (b i)}
  have h : ∀ᶠ t in 𝓝 0, ∀ i, b i t ≠ 0 → Normal (b i) := by
    apply eventually_all.mpr
    intro i
    rcases hs i with hi|hi
    · exact hi.mono fun _ hz he => (he hz).elim
    exact .of_forall fun _ _ => hi
  obtain ⟨_,⟨j,hj⟩,hj'⟩ := (hn.and_eventually h).exists
  letI : Nonempty J := ⟨⟨j,hj' j hj⟩⟩
  choose a ha using fun i : J => i.property
  obtain ⟨i,hi⟩ := minimal_exp a (fun i j => (ha i).comparable (ha j) (hd _ _))
  refine ⟨a i,?_⟩
  filter_upwards [h,eventually_all.mpr fun j => (ha j).near_ne] with t ht he
  constructor
  · rintro ⟨j,hj⟩ l hl
    let k : J := ⟨j,ht j hj⟩
    exact (he k).mp hj l ((Nat.pos_of_ne_zero hl).trans_le (hi k l)).ne'
  exact fun hz => ⟨i.val,(he i).mpr hz⟩

theorem exists_difference_lift (hF : (F : Filter (Vec n)) ≤ 𝓝 x)
    {S T : Set (Vec n)} (hs : ZerosAt S x) (ht : ZerosAt T x)
    (hm : ∀ᶠ y in (F : Filter (Vec n)), y ∈ S \ T) :
    ∃ (k : ℕ) (g : Vec k → Vec n) (a : Ex k), k ≤ n ∧ AnalyticAt ℂ g 0 ∧ g 0 = x ∧
      (F : Filter (Vec n)) ≤ map g (𝓝 0) ∧
      ∀ᶠ t in 𝓝 0, g t ∈ S \ T ↔ ∀ i, a i ≠ 0 → t i ≠ 0 := by
  classical
  obtain ⟨A,ha,hs⟩ := hs
  obtain ⟨B,hb,ht⟩ := ht
  let c : ↥A ⊕ (↥B ⊕ (↥B × ↥B)) → Vec n → ℂ :=
    Sum.elim Subtype.val (Sum.elim Subtype.val (fun p y => p.1.val y - p.2.val y))
  have hc (i) : AnalyticAt ℂ (c i) x := by
    rcases i with i|i|⟨i,j⟩
    · exact ha i.val i.property
    · exact hb i.val i.property
    exact (hb i.val i.property).fun_sub (hb j.val j.property)
  obtain ⟨k,g,hk,hg,h₀,hl,hc'⟩ := exists_simple_lift hF c hc
  have hlim : Tendsto g (𝓝 0) (𝓝 x) := by simpa only [h₀] using hg.continuousAt.tendsto
  have hl' := hl.trans (map_mono nhdsWithin_le_nhds)
  have hz (i : ↥A) : ∀ᶠ t in 𝓝 0, i.val (g t) = 0 := by
    apply (hc' (.inl i)).zero_of_ultra hl
    filter_upwards [hm,hF hs] with t hm hs
    exact hs.mp hm.1 _ i.property
  have hS : ∀ᶠ t in 𝓝 0, g t ∈ S := by
    filter_upwards [hlim.eventually hs,eventually_all.mpr hz] with t he hz
    exact he.mpr fun f hf => hz ⟨f,hf⟩
  have hT : ∀ᶠ t in 𝓝 0, g t ∉ T ↔ ∃ i : ↥B, i.val (g t) ≠ 0 := by
    filter_upwards [hlim.eventually ht] with t ht
    rw [ht]
    push Not
    exact ⟨fun ⟨f,hf,h⟩ => ⟨⟨f,hf⟩,h⟩,fun ⟨i,hi⟩ => ⟨i.val,i.property,hi⟩⟩
  have hn : ∃ᶠ t in 𝓝 0, g t ∉ T := by
    intro h
    have hu : ∀ᶠ t in (F : Filter (Vec n)), ¬ t ∉ T := hl' h
    obtain ⟨_,hp,hq⟩ := (hm.and hu).exists
    exact hq hp.2
  obtain ⟨a,he⟩ := exclude (fun i : ↥B => i.val ∘ g)
    (fun i => hc' (.inr (.inl i))) (fun i j => hc' (.inr (.inr (i,j))))
    ((hn.and_eventually hT).mono fun _ h => h.2.mp h.1)
  refine ⟨k,g,a,hk,hg,h₀,hl',?_⟩
  filter_upwards [hS,hT,he] with t hs ht he
  exact (and_iff_right hs).trans (ht.trans he)


end
end ZilberPink.ComplexGerms.Resolution
