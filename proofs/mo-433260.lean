import OMAStatements.S_mo_433260

open OMA.S_mo_433260 Configuration

namespace DerivedPlane

-- Bit p of row l records incidence of point p on line l.
def inc {n : ℕ} (rows : Fin n → ℕ) : Inc n := fun l p => (rows l).testBit p

-- The intersection mask of two distinct lines must have exactly one bit set.
theorem certify {n : ℕ} (rows : Fin n → ℕ)
    (hm : ∀ l m, l ≠ m → let w := rows l &&& rows m
      w = 2 ^ w.log2 ∧ w.log2 < n)
    (hout : ∀ l, ∃ p, inc rows l p = false)
    (hoff : ∀ p, ∃ l, inc rows l p = false)
    (hcfg : ∃ a b c i j k, inc rows j a = false ∧ inc rows k a = false ∧
      inc rows i b = false ∧ inc rows j b = true ∧ inc rows k b = true ∧
      inc rows i c = false ∧ inc rows j c = true ∧ inc rows k c = false) :
    isPlane (inc rows) := by
  let : Membership (Fin n) (Fin n) := ⟨fun l p => inc rows l p = true⟩
  have meet (l m : Fin n) (hlm : l ≠ m) : ∃! p : Fin n, p ∈ l ∧ p ∈ m := by
    obtain ⟨hpow,hlt⟩ := hm l m hlm
    let k : Fin n := ⟨_, hlt⟩
    have hk (p : Fin n) : (p ∈ l ∧ p ∈ m) ↔ p = k := by
      change ((rows l).testBit p = true ∧ (rows m).testBit p = true) ↔ p = k
      rw [← Bool.and_eq_true, ← Nat.testBit_and]
      conv_lhs => rw [hpow, Nat.testBit_two_pow]
      simp [k, Fin.ext_iff, eq_comm]
    exact ⟨k, (hk k).mpr rfl, fun p hp => (hk p).mp hp⟩
  let : HasPoints (Fin n) (Fin n) := {
    exists_point := fun l => by
      obtain ⟨p,hp⟩ := hout l
      exact ⟨p, fun h => Bool.noConfusion (hp.symm.trans h)⟩
    exists_line := fun p => by
      obtain ⟨l,hl⟩ := hoff p
      exact ⟨l, fun h => Bool.noConfusion (hl.symm.trans h)⟩
    eq_or_eq := by
      intro p q l m hp hq hp' hq'
      by_cases h : l = m
      · exact Or.inr h
      · exact Or.inl ((meet l m h).unique ⟨hp,hp'⟩ ⟨hq,hq'⟩)
    mkPoint := fun h => (meet _ _ h).exists.choose
    mkPoint_ax := fun h => (meet _ _ h).exists.choose_spec }
  let : HasLines (Fin n) (Fin n) := HasPoints.hasLines rfl
  obtain ⟨a,b,c,i,j,k,h1,h2,h3,h4,h5,h6,h7,h8⟩ := hcfg
  exact ⟨{ ‹HasPoints (Fin n) (Fin n)›, ‹HasLines (Fin n) (Fin n)› with
    exists_config := ⟨a,b,c,i,j,k, by simpa [Membership.mem] using h1,
      by simpa [Membership.mem] using h2, by simpa [Membership.mem] using h3, h4, h5,
      by simpa [Membership.mem] using h6, h7, by simpa [Membership.mem] using h8⟩ }⟩

-- Affine points are pairs over F₉ = F₃[i], i² = -1, followed by ten directions at infinity.
-- Start with the six graphs of nonreal slopes and the four subgroups U × U, for
-- F₃-lines U in F₉. The table lists their affine cosets completed at infinity.
def rows (i : Fin 91) : ℕ :=
  (#[2571328622551862173794305, 2456220886060465360273410, 2494590130890560269058052, 3626814933296526477230600, 2720092470627619034891280, 3022333286262892472043552, 2437040864823420146421824, 2422648945752898311561344,
     2427446252026339248849152, 4855183328712376946016257, 4841606813586089547141122, 4847509339906864710688772, 4986830537378291276972040, 4873505273257364783398928, 4911299197601832327512096, 6044702921122222494976064,
     5138082379460319719195264, 5440461354330546832934144, 9709224688185918344929281, 9746978255850537675145218, 9822541884087219100061700, 9973933196317720096866312, 10275943326884282797260816, 10880479968780417793294368,
     9678490399375863945626688, 9681442171162182599837824, 9691476760838416575234816, 19947423642632166909677569, 20552034155663819098038274, 19645118378233116911222788, 19353438726809233618403336, 19364064339507315995115536,
     19348125920321650207883296, 19418391731273273188549184, 19493970346741613578945664, 19380602422553669999266048, 38987876705917921325613057, 39290126175115101924786178, 39894561558957752131321860, 38690500780919909594957832,
     38695367261750828514411024, 38704591786999458513814560, 38724585832216672323780672, 38763545294901822794764416, 38837332291462993541341440, 77380775589216396584747009, 77390290652645512689352706, 77376272284574663164592132,
     77447400686967534890517512, 77523548792494164625328144, 77411392606611301807948320, 77975725165275438358995008, 78580196866377506678390912, 77673521093093144180297984, 154742504910672534364229127, 154742504910672534377099320,
     154742504910672534480060864, 154742504910919306942873600, 154742504912646715006255104, 154742504926465979513307136, 154775626165757669428690944, 155007474951353614892793856, 156862265236121178605617152, 309485011136396169714860105,
     309485012451447270704939154, 309485015081549472685097252, 309485683127508775645254144, 309486356433672482565727232, 309487703045999896406673408, 309829742577163012007002112, 310174475332980955289223168, 310863940844616841853665280,
     620259225692532311010050321, 619432811558018097189224546, 619631150950301508506222732, 618970024570226264118534656, 618970021411549259843552256, 618970022169631740869548032, 618972537623256235516362752, 618970923533149762396618752,
     618971310914775315945357312, 1237941524253942892424331425, 1237942492711701121245118730, 1237940814051586857955754068, 1238700340289122309387665920, 1239196188769823636228019200, 1238336718069941336371406848, 1237940042185709498803683328,
     1237940044077228557871874048, 1237940040798595522153676800, 2473462226931531291448836096] : Array (ℕ))[i.val]'i.isLt

def smallRows (i : Fin 13) : ℕ :=
  (#[519, 568, 960, 1097, 1170, 1316, 2321, 2146,
     2188, 4257, 4362, 4180, 7680] : Array (ℕ))[i.val]'i.isLt

def points (i : Fin 13) : Fin 91 :=
  (#[0, 1, 2, 3, 4, 5, 6, 7,
     8, 87, 88, 89, 90] : Array (Fin 91))[i.val]'i.isLt

def lines (i : Fin 13) : Fin 91 :=
  (#[54, 55, 56, 63, 64, 65, 72, 73,
     74, 81, 82, 83, 90] : Array (Fin 91))[i.val]'i.isLt

-- These permutations are the affine maps (x,y) ↦ (x+cy,-y) for c = 0,1,
-- extended to the corresponding actions on directions and on lines.
def p0 (i : Fin 91) : Fin 91 :=
  (#[0, 1, 2, 3, 4, 5, 6, 7,
     8, 18, 19, 20, 21, 22, 23, 24,
     25, 26, 9, 10, 11, 12, 13, 14,
     15, 16, 17, 54, 55, 56, 57, 58,
     59, 60, 61, 62, 72, 73, 74, 75,
     76, 77, 78, 79, 80, 63, 64, 65,
     66, 67, 68, 69, 70, 71, 27, 28,
     29, 30, 31, 32, 33, 34, 35, 45,
     46, 47, 48, 49, 50, 51, 52, 53,
     36, 37, 38, 39, 40, 41, 42, 43,
     44, 84, 86, 85, 81, 83, 82, 87,
     88, 89, 90] : Array (Fin 91))[i.val]'i.isLt

def p1 (i : Fin 91) : Fin 91 :=
  (#[0, 1, 2, 3, 4, 5, 6, 7,
     8, 19, 20, 18, 22, 23, 21, 25,
     26, 24, 11, 9, 10, 14, 12, 13,
     17, 15, 16, 57, 58, 59, 60, 61,
     62, 54, 55, 56, 76, 77, 75, 79,
     80, 78, 73, 74, 72, 68, 66, 67,
     71, 69, 70, 65, 63, 64, 33, 34,
     35, 27, 28, 29, 30, 31, 32, 52,
     53, 51, 46, 47, 45, 49, 50, 48,
     44, 42, 43, 38, 36, 37, 41, 39,
     40, 82, 81, 86, 85, 84, 83, 87,
     88, 89, 90] : Array (Fin 91))[i.val]'i.isLt

def g0 (i : Fin 91) : Fin 91 :=
  (#[27, 28, 29, 30, 31, 32, 33, 34,
     35, 45, 46, 47, 48, 49, 50, 51,
     52, 53, 36, 37, 38, 39, 40, 41,
     42, 43, 44, 0, 1, 2, 3, 4,
     5, 6, 7, 8, 18, 19, 20, 21,
     22, 23, 24, 25, 26, 9, 10, 11,
     12, 13, 14, 15, 16, 17, 54, 55,
     56, 60, 61, 62, 57, 58, 59, 63,
     64, 65, 69, 70, 71, 66, 67, 68,
     72, 73, 74, 78, 79, 80, 75, 76,
     77, 81, 82, 83, 87, 88, 89, 84,
     85, 86, 90] : Array (Fin 91))[i.val]'i.isLt

def g1 (i : Fin 91) : Fin 91 :=
  (#[9, 10, 11, 12, 13, 14, 15, 16,
     17, 0, 1, 2, 3, 4, 5, 6,
     7, 8, 45, 46, 47, 48, 49, 50,
     51, 52, 53, 36, 37, 38, 39, 40,
     41, 42, 43, 44, 27, 28, 29, 30,
     31, 32, 33, 34, 35, 18, 19, 20,
     21, 22, 23, 24, 25, 26, 54, 55,
     56, 61, 62, 60, 59, 57, 58, 63,
     64, 65, 70, 71, 69, 68, 66, 67,
     72, 73, 74, 79, 80, 78, 77, 75,
     76, 81, 82, 83, 88, 89, 87, 86,
     84, 85, 90] : Array (Fin 91))[i.val]'i.isLt

set_option maxHeartbeats 4000000 in
theorem rows_plane : isPlane (inc rows) := by
  apply certify
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨2,69,1,0,1,9, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
theorem smallRows_plane : isPlane (inc smallRows) := by
  apply certify
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨1,3,4,0,1,3, by decide +kernel⟩


end DerivedPlane

open DerivedPlane in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_433260.main := by
  have hp0 : Function.Involutive p0 := by unfold Function.Involutive; decide +kernel
  have hp1 : Function.Involutive p1 := by unfold Function.Involutive; decide +kernel
  have hg0 : Function.Involutive g0 := by unfold Function.Involutive; decide +kernel
  have hg1 : Function.Involutive g1 := by unfold Function.Involutive; decide +kernel
  refine ⟨3, by decide +kernel, inc rows, inc smallRows, points, lines,
    hp0.toPerm p0, hp1.toPerm p1, rows_plane, smallRows_plane, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun {i j} => (by decide +kernel : ∀ i j, points i = points j → i = j) i j
  · exact fun {i j} => (by decide +kernel : ∀ i j, lines i = lines j → i = j) i j
  · decide +kernel
  · intro h
    have hz := DFunLike.congr_fun h (9 : Fin 91)
    exact (by decide +kernel : p0 9 ≠ p1 9) hz
  · refine ⟨hp0, ⟨hg0.toPerm g0, ?_⟩, ?_⟩
    · change ∀ l p, inc rows (g0 l) (p0 p) = inc rows l p
      decide +kernel
    · change ∀ p, p0 p = p ↔ ∃ i, points i = p
      decide +kernel
  · refine ⟨hp1, ⟨hg1.toPerm g1, ?_⟩, ?_⟩
    · change ∀ l p, inc rows (g1 l) (p1 p) = inc rows l p
      decide +kernel
    · change ∀ p, p1 p = p ↔ ∃ i, points i = p
      decide +kernel
