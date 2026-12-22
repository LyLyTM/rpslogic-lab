# rpslogic-lab

Mô phỏng chính xác quy mô nhỏ **logic kéo–búa–bao (rock-paper-scissors,
RPS)**: logic tam phân trội tuần hoàn, trong đó tính bất đối xứng gương
(chirality) là một tài nguyên tính toán đo được bằng số cổng.

Nguồn cảm hứng: Young-Kyun Kwon, *Rock-paper-scissors logic: chirality as
a resource for physical computation*, arXiv:2612.32960 (nộp 20/12/2026).
Chỉ đọc abstract; mô hình dưới đây là **tái dựng tường minh** ở mức đại số
và phasor, không tuyên bố tái lập chứng minh, mô phỏng dao động tử
parametron hay half-adder 20 dao động tử của tác giả. Hai con số của
abstract được đối chiếu trực tiếp: phép max/min giảm từ **14 xuống 4 cổng**
khi chirality lập trình được — tái lập đúng tuyệt đối ở mục 3.

## Mô hình tái dựng

Trạng thái là `Z_n`. Phép hai ngôi bất biến dịch tuần hoàn có dạng
`f(a,b) = a + g(b-a)`; giao hoán tương đương `g(-d) = g(d) - d`, lũy đẳng
`g(0) = 0`, và "bảo toàn" (conservative/selective) nghĩa là
`g(d) ∈ {0, d}`: đầu ra luôn là một trong hai đầu vào.

Cổng phasor: trạng thái `k` là phasor `exp(2πik/n)`, đầu ra là trạng thái
gần nhất theo góc với `exp(iφ)(ζ^a + ζ^b)`, `φ` là bias pha hằng. Mọi so
sánh góc là `Fraction` chính xác (góc đo theo đơn vị π).

Cây biểu thức: lá là biến `x, y` và hằng `0, 1, 2` (kích thước 0), mỗi
cổng cộng 1. BFS chính xác trên toàn bộ `3^9 = 19.683` hàm
`{0,1,2}² → {0,1,2}` nên kích thước tối thiểu là chứng minh được, không
phải ước lượng.

## Phát hiện chính

**1. Chỉ số trạng thái lẻ mới có phép giao hoán bất biến dịch; phép chọn
lọc tất yếu phá phản xạ.** Census vét cạn `n = 1..9`: `n` chẵn cho **0 phép**
(kể cả không chọn lọc — cặp tự đối `d = n/2` đòi `g(d) = g(d) - n/2`, vô
lý); `n` lẻ cho `n^((n-1)/2)` phép (n=3: 3, n=5: 25, n=7: 343, n=9: 6.561),
trong đó `2^((n-1)/2)` phép chọn lọc (2, 4, 8, 16) và đúng **1 phép đối
xứng phản xạ** — phép trung điểm `g(d) = d(n+1)/2 mod n`, đầu ra là trạng
thái thứ ba không ai chọn (`f(0,1) = 2` ở n=3). Vì phép đối xứng phản xạ
duy nhất không chọn lọc, mọi phép chọn lọc đều phá phản xạ và ghép cặp
gương với nhau. Ở n=3 hai phép chọn lọc là **W** (thắng: 1 thắng 0, 2 thắng
1, 0 thắng 2) và gương **L** (thua).

**2. Bias pha hằng chỉ thực hiện được phép chọn lọc ở đúng n = 3.** Với
`φ/π ∈ (0, 1/3)` cổng phasor là đúng W, `φ/π ∈ (-1/3, 0)` là đúng L, hòa
tại `φ = 0, ±π/3`. Mọi `n` lẻ ≥ 5 đều hỏng ở cặp chứng kiến `(0,2)`: tổng
phasor chỉ đúng vào trạng thái 1 (đầu ra không thuộc đầu vào) với mọi bias
nhỏ; `n` chẵn hỏng vì hai đầu vào đối cực triệt tiêu tổng. Biên góc xấu
nhất là `min(|φ|, π/3 - |φ|)`, tối ưu `π/6` (30°) tại `φ = π/6` — hai đầu
vào khác nhau ràng buộc qua `|φ|` (tổng không bias nằm đúng trên biên
quyết định), hai đầu vào bằng nhau ràng buộc qua `π/3 - |φ|`.

**3. Chirality lập trình được: max/min từ 14 xuống 4 cổng — khớp abstract.**
BFS chính xác: chỉ một chirality (W) thì max và min đều cần đúng **14
cổng**; có cả W và L thì đều còn **4 cổng**, ví dụ
`max = W(L(x,y), L(2, W(x,y)))`. Toàn cảnh: đường kính (kích thước tối
thiểu lớn nhất trên 19.683 hàm) **20 so 13**, kích thước trung bình
`77224/6561 ≈ 11,77` so `147029/19683 ≈ 7,47`. Hàm khó nhất là hiệu
`(x-y) mod 3` (20 cổng một chirality) và tổng `(x+y) mod 3` (19 so 13);
carry của half-adder tam phân rẻ bất ngờ: **6 so 3**, với biểu thức một
chirality dạng chuỗi hằng lồng nhau `W(0,W(1,W(2,W(0,W(1,W(x,y))))))`.
Bất đối xứng chirality hiện ở hàm một biến: `shift_x` tốn 4 cổng với W
nhưng 8 với L, `refl_x` ngược lại 6 so 4 — trong khi max/min đối xứng
gương nên cùng 14 ở cả hai chirality đơn.

**4. Hằng số là thiết yếu; dịch/phản xạ phụ trợ chỉ cứu được một phần.**
Không có hằng, bao đóng của `{x, y}` chỉ có **4 hàm** (cả hai chirality)
hoặc 3 hàm (một chirality) — max/min không tới được. Thêm cổng một ngôi
phản xạ hoặc dịch tuần hoàn (tính 1 cổng mỗi lần dùng) đưa max/min từ 14
xuống **8**, vẫn gấp đôi mức 4 của chirality lập trình được; đường kính
14 (phản xạ) / 16 (dịch) so 20. Chirality thứ hai rẻ hơn mọi phép phụ trợ
một ngôi đã thử.

**5. Trọng số đầu vào và tín hiệu bơm vào không thay được chirality.**
Trọng số lệch (1, r) giữ giao hoán khi `r ∈ {3/4, 1, 5/4}` tại bias 15°
nhưng phá giao hoán 6/9 cặp khi `r ∈ {1/2, 3/2, 2}`. Ngưỡng lệch biên độ
làm lật cổng trên đầu vào (0,1): `η = 0` tại bias 0, `-(2-√3) ≈ -0,268`
tại 15°, `-1/2` tại 30° — bias càng gần tối ưu càng chịu lệch biên độ.
Quét lưới tín hiệu bơm `βζ^s` cho n=5 (β tới 3, năm hướng, năm bias):
dưới ràng buộc giao hoán + lũy đẳng, tối đa **21/25** ô chọn lọc — tín
hiệu bơm không sửa được tính không chọn lọc ở n=5. Đa số phasor ba đầu
vào bằng đúng trung vị trừ khi ba đầu vào khác nhau hết, lúc đó tổng
phasor triệt tiêu chính xác và cổng không xác định.

**6. Bắt pha dưới nhiễu: drift tăng xác suất đúng nhưng kéo dài thời gian
bắt trung bình.** Bước ngẫu nhiên lệch trên 12 bin pha, hấp thụ ở hai biên:
xác suất bắt đúng đích từ bin 1 là `1/12` (không drift), `177147/527345
≈ 0,336` (p=3/5), `2048/4095 ≈ 0,500` (p=2/3) — drift biến đỉnh rào thành
đồng xu công bằng. Nhưng thời gian hấp thụ trung bình từ bin 1 *tăng* từ
11 lên `6827/455 ≈ 15,0` bước ở p=2/3: đi bộ ngừng bị hấp thụ nhanh ở
biên gần và thay vào đó đi hết quãng tới đích. Độ tin cậy và độ trễ đánh
đổi ngược chiều nhau ngay trong mô hình đồ chơi chính xác này.

## Chạy

```bash
python3 -m unittest discover -s tests   # 20 test, ~0,2 giây
PYTHONPATH=. python3 benchmarks/benchmark.py   # 9 bảng, ~50 giây
```

Thư viện chuẩn thuần, Python ≥ 3.10. Bảng 6–7 của benchmark là quét lưới
số học trên tổng phasor (đã ghi rõ); mọi bảng còn lại là `Fraction`/vét cạn
chính xác.

## English summary

Exact small-scale reconstruction of rock-paper-scissors logic
(arXiv:2612.32960, abstract only). Census: commutative
cyclic-translation-equivariant idempotent operations exist only for odd
state counts (`n^((n-1)/2)` of them, `2^((n-1)/2)` selective, exactly one
reflection-symmetric midpoint op), so selective operations necessarily
break reflection symmetry. A constant phase bias on an equal-weight phasor
sum realizes a selective operation only for n = 3 (win for bias in
(0, π/3), its mirror for negative bias, optimal angular margin π/6 at
π/6); every odd n ≥ 5 fails on the witness pair (0, 2). Exact BFS over all
19,683 ternary functions of two variables reproduces the abstract's
headline numbers: maximum and minimum need exactly **14 gates** with one
chirality and **4 gates** with programmable chirality; diameter 20 vs 13,
mean minimum size 11.77 vs 7.47. Constants are essential (closure of
{x, y} has 4 functions), auxiliary unary reflection/shift only reach 8
gates for max/min, unequal input weights break commutativity beyond a
bias-dependent threshold, and an injected signal cannot make n = 5
selective (best 21/25 entries under commutativity + idempotence).
