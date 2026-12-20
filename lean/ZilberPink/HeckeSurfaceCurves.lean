import ZilberPink.HeckeLiftCarriers

/-!
# Two disjoint correspondence pairs on an irreducible surface

Only coordinates that are generically independent are used.
The source need not be smooth along the surface or the curves.
-/

namespace ZilberPink.Legendre.HeckeSurface

open Set Function Coordinates AffineLine Factors DisjointCusp HeckeLift PeriodSquare
open TriangleCusp (edgeRegular)
noncomputable section
variable {S : ModelObj} {f : Fin 4 → S.X → Space twice} {Y Z : Subvariety S.X}
    (hf : ∀ i, S.M.RegularInCharts line.M (f i))

def curves (f : Fin 4 → S.X → Space twice) (Y : Subvariety S.X) :=
  {Z | Z ≤ Y ∧ sdim Z = 1 ∧ ∀ x ∈ (Z : Set S.X), TwoPairs (values f x)}

def rotate : Fin 4 → Fin 4 := ![2,3,0,1]

theorem injective_rotate : Injective rotate := by decide

include hf in
theorem carrier (hZ : Z ∈ curves f Y) {x y : S.X} (hx : x ∈ (Z : Set S.X)) (hy : y ∈ (Z : Set S.X))
    (hn : edge f 0 1 x ≠ edge f 0 1 y) : Z ∈ carriers f Y := by
  letI := plane.M.t1
  obtain ⟨hz,hd,hm⟩ := hZ
  let π := edgeRegular hf 0 1
  let C := π.imageClosure Z
  have h₁ : ZilberPink.point (edge f 0 1 x) < C := by
    have hh : edge f 0 1 x ∈ (C : Set plane.X) := subset_closure ⟨x,hx,rfl⟩
    have ht : edge f 0 1 y ∈ (C : Set plane.X) := subset_closure ⟨y,hy,rfl⟩
    refine lt_of_le_of_ne (singleton_subset_iff.mpr hh) fun h => ?_
    rw [←h] at ht
    exact hn (show edge f 0 1 y = edge f 0 1 x from ht).symm
  have hc : sdim C = 1 := by
    have ht := sdim_strictMono plane.smooth.1 h₁
    rw [plane.point_dim] at ht
    have he : sdim C ≤ sdim Z := π.sdim_imageClosure_le Z
    omega
  obtain ⟨z,hz',hp⟩ := exists_pattern hf Z
  obtain ⟨G,hr,hg⟩ := hp.curve 0 1 (hm _ hz').1
  have hG : (C : Set plane.X) ⊆ G.hull := closure_minimal (image_subset_iff.mpr hg) G.variety.isClosed
  exact ⟨hz,hd,fun _ h => (hm _ h).2,exists_carries π hd.le hc (fun _ h => Graph.match_of_mem_hull hr (hG h))⟩

include hf in
theorem finite_varying (hd : sdim Y ≤ 2) (he : ∃ x ∈ (Y : Set S.X), Free (values f x)) :
    {Z ∈ curves f Y | ∃ x ∈ (Z : Set S.X), ∃ y ∈ (Z : Set S.X), values f x ≠ values f y}.Finite := by
  have hg : ∀ i, S.M.RegularInCharts line.M ((f ∘ rotate) i) := fun i => hf (rotate i)
  have he' : ∃ x ∈ (Y : Set S.X), Free (values (f ∘ rotate) x) := by
    obtain ⟨x,hx,h⟩ := he
    exact ⟨x,hx,h.restrict injective_rotate⟩
  refine ((finite_carriers hf hd he).union (finite_carriers hg hd he')).subset ?_
  rintro Z ⟨hZ,x,hx,y,hy,hn⟩
  by_cases h : edge f 0 1 x = edge f 0 1 y
  swap
  · exact .inl (carrier hf hZ hx hy h)
  refine .inr (carrier hg ⟨hZ.1,hZ.2.1,fun _ ht => ⟨(hZ.2.2 _ ht).2,(hZ.2.2 _ ht).1⟩⟩ hx hy ?_)
  intro hh
  apply hn
  funext i
  fin_cases i
  · exact congrArg (fun x : Plane => coord x.fst) h
  · exact congrArg (fun x : Plane => coord x.snd) h
  · exact congrArg (fun x : Plane => coord x.fst) hh
  · exact congrArg (fun x : Plane => coord x.snd) hh

include hf in
theorem finite_curves (hi : Injective (values f)) (hd : sdim Y ≤ 2)
    (he : ∃ x ∈ (Y : Set S.X), Free (values f x)) : (curves f Y).Finite := by
  letI := S.M.t1
  refine (finite_varying hf hd he).subset fun Z hZ => ⟨hZ,?_⟩
  obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
  have hn : ¬ (Z : Set S.X) ⊆ {x} := by
    intro hh
    have ht := (sdim_strictMono S.smooth.1).monotone (show Z ≤ ZilberPink.point x from hh)
    rw [hZ.2.1,S.point_dim] at ht
    omega
  obtain ⟨y,hy,hn⟩ := not_subset.mp hn
  exact ⟨y,hy,x,hx,hi.ne hn⟩

end
end ZilberPink.Legendre.HeckeSurface
