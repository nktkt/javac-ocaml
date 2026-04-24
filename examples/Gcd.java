class Gcd {
  static int gcd(int a, int b) {
    if (b == 0) return a;
    return gcd(b, a % b);
  }
  public static void main(String[] args) {
    System.out.println("gcd(48, 180) = " + gcd(48, 180));
    System.out.println("gcd(1071, 462) = " + gcd(1071, 462));
  }
}
